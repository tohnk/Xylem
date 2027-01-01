#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <math.h>
#include <poll.h>
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <crt_externs.h>
#define xy_get_environ() (*_NSGetEnviron())
#else
#include <sys/random.h>
extern char **environ;
#define xy_get_environ() (environ)
#endif

static int32_t g_xylem_argc = 0;
static char **g_xylem_argv = NULL;

void xylem_init_args(int32_t argc, char **argv) {
    g_xylem_argc = (argc > 0) ? argc : 0;
    g_xylem_argv = argv;
}

/* ============================================================================
 * Xylem Minimal C/OS Runtime Shim (Milestones 3-5 + Stages 2 & 3)
 * - Deterministic trapping (`xylem_trap`)
 * - Thread-safe atomic tracked heap allocations & leak checking (`XYLEM_CHECK_LEAKS=1`)
 * - Valid UTF-8 `String` (strict RFC 3629 validation, never silent U+FFFD)
 * - Contiguous owned `Array a` (in-place growth, swap, append, OOB trapping)
 * - Stage 2 heaps: runtime-tagged `Arena a`, generational `SlotMap a`, compacting `GcArena a`
 * - Stage 3 concurrency: `Par` fork-join (`pthread`), `Task.scope`, linear `Channel`, `Oneshot`, `ReqChannel`
 * - Layer 3 linear IO capabilities (`Console`, `File`) with FD leak tracking
 * ============================================================================ */

static _Atomic int64_t g_live_allocs = 0;
static _Atomic int64_t g_live_files = 0;
static _Atomic int64_t g_live_sync_objs = 0;
static _Atomic uint64_t g_next_heap_uid = 1;
static _Atomic uint64_t g_next_arena_uid = 1;
static _Atomic uint64_t g_next_compact_uid = 1;

__attribute__((noreturn))
void xylem_trap(const char *msg);

static uint64_t xylem_next_uid(void) {
    uint64_t uid = atomic_fetch_add_explicit(&g_next_heap_uid, 1, memory_order_relaxed);
    if (uid == 0 || uid == UINT64_MAX) {
        xylem_trap("heap uid overflow");
    }
    return uid;
}

static uint32_t xylem_next_arena_uid(void) {
    uint64_t uid = atomic_fetch_add_explicit(&g_next_arena_uid, 1, memory_order_relaxed);
    if (uid == 0 || uid > 0xFFFFFFFFULL) {
        xylem_trap("arena uid overflow");
    }
    return (uint32_t)uid;
}

static uint16_t xylem_next_compact_uid(void) {
    uint64_t uid = atomic_fetch_add_explicit(&g_next_compact_uid, 1, memory_order_relaxed);
    if (uid == 0 || uid > 0xFFFFULL) {
        xylem_trap("compact slotmap uid overflow");
    }
    return (uint16_t)uid;
}

/* ========================== Stage 9: Trap Recovery (`Trap.catchPure` & `CrashSnapshot`) ========================== */

#define XY_TRAP_TOMBSTONE ((void *)(uintptr_t)1)
#define XY_CRASH_SNAP_SLOTS 16

typedef struct XyTrapFrame {
    jmp_buf jb;
    const char *trap_msg;
    void **ptrs;
    size_t count;
    size_t used;
    size_t cap;
    struct XyTrapFrame *parent;
} XyTrapFrame;

static _Thread_local XyTrapFrame *g_tls_trap_frame = NULL;

typedef struct XyCrashSnapshot {
    pthread_mutex_t commit_mu;
    char *path;
    char *tmp_path;
    uint8_t *buf[2];
    size_t len[2];
    size_t cap[2];
    _Atomic int active_idx; /* -1 before first commit, else 0 or 1 */
} XyCrashSnapshot;

static _Atomic(XyCrashSnapshot *) g_crash_snapshots[XY_CRASH_SNAP_SLOTS];
static _Atomic bool g_in_fatal_trap = false;

static size_t xy_ptr_hash(const void *p) {
    uintptr_t x = (uintptr_t)p;
    x ^= x >> 33;
    x *= (uintptr_t)0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    return (size_t)x;
}

static void xy_trap_frame_grow(XyTrapFrame *f) {
    size_t new_cap = (f->cap == 0) ? 64 : (f->cap * 2);
    void **nt = (void **)calloc(new_cap, sizeof(void *));
    if (nt == NULL) {
        return;
    }
    size_t mask = new_cap - 1;
    size_t ncount = 0;
    for (size_t i = 0; i < f->cap; i++) {
        void *p = f->ptrs[i];
        if (p != NULL && p != XY_TRAP_TOMBSTONE) {
            size_t idx = xy_ptr_hash(p) & mask;
            while (nt[idx] != NULL) {
                idx = (idx + 1) & mask;
            }
            nt[idx] = p;
            ncount++;
        }
    }
    free(f->ptrs);
    f->ptrs = nt;
    f->cap = new_cap;
    f->count = ncount;
    f->used = ncount;
}

static void xy_trap_frame_add(XyTrapFrame *f, void *p) {
    if (f->cap == 0 || (f->used + 1) * 2 >= f->cap) {
        xy_trap_frame_grow(f);
    }
    if (f->cap == 0) return;
    size_t mask = f->cap - 1;
    size_t idx = xy_ptr_hash(p) & mask;
    size_t first_tomb = (size_t)-1;
    for (;;) {
        void *cur = f->ptrs[idx];
        if (cur == NULL) {
            size_t slot = (first_tomb != (size_t)-1) ? first_tomb : idx;
            f->ptrs[slot] = p;
            f->count++;
            if (first_tomb == (size_t)-1) f->used++;
            return;
        }
        if (cur == XY_TRAP_TOMBSTONE && first_tomb == (size_t)-1) {
            first_tomb = idx;
        }
        idx = (idx + 1) & mask;
    }
}

static void xy_trap_frame_remove(XyTrapFrame *f, void *p) {
    if (f->cap == 0 || f->count == 0) return;
    size_t mask = f->cap - 1;
    size_t idx = xy_ptr_hash(p) & mask;
    for (size_t probe = 0; probe < f->cap; probe++) {
        void *cur = f->ptrs[idx];
        if (cur == NULL) return;
        if (cur == p) {
            f->ptrs[idx] = XY_TRAP_TOMBSTONE;
            f->count--;
            return;
        }
        idx = (idx + 1) & mask;
    }
}

/* Lock-free, allocation-free POSIX write + fsync + atomic rename of all committed CrashSnapshots. */
static void xy_crash_snapshot_flush_fatal(void) {
    if (atomic_exchange_explicit(&g_in_fatal_trap, true, memory_order_acq_rel)) {
        return;
    }
    for (int i = 0; i < XY_CRASH_SNAP_SLOTS; i++) {
        XyCrashSnapshot *snap = atomic_load_explicit(&g_crash_snapshots[i], memory_order_acquire);
        if (snap == NULL) continue;
        int idx = atomic_load_explicit(&snap->active_idx, memory_order_acquire);
        if (idx != 0 && idx != 1) continue;
        const uint8_t *data = snap->buf[idx];
        size_t len = snap->len[idx];
        int fd = open(snap->tmp_path, O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd < 0) continue;
        size_t written = 0;
        bool ok = true;
        while (written < len) {
            ssize_t w = write(fd, data + written, len - written);
            if (w < 0) {
                if (errno == EINTR) continue;
                ok = false;
                break;
            }
            written += (size_t)w;
        }
        if (ok) {
            (void)fsync(fd);
        }
        close(fd);
        if (ok) {
            (void)rename(snap->tmp_path, snap->path);
        }
    }
}

/* Immediate deterministic trap for unproved Layer 2/3 runtime invariant violations. */
__attribute__((noreturn))
void xylem_trap(const char *msg) {
    if (g_tls_trap_frame != NULL) {
        g_tls_trap_frame->trap_msg = (msg != NULL) ? msg : "runtime trap";
        longjmp(g_tls_trap_frame->jb, 1);
    }
    xy_crash_snapshot_flush_fatal();
    if (msg != NULL) {
        fprintf(stderr, "xylem trap: %s\n", msg);
    } else {
        fprintf(stderr, "xylem trap\n");
    }
    fflush(stderr);
    abort();
}

static int64_t xylem_checked_add_i64(int64_t a, int64_t b, const char *msg) {
    if (a < 0 || b < 0 || a > INT64_MAX - b) {
        xylem_trap(msg);
    }
    return a + b;
}

static int64_t xylem_checked_mul_i64(int64_t a, int64_t b, const char *msg) {
    if (a < 0 || b < 0) {
        xylem_trap(msg);
    }
    if (a != 0 && b > INT64_MAX / a) {
        xylem_trap(msg);
    }
    return a * b;
}

void *xylem_alloc(int64_t bytes) {
    if (bytes < 0) {
        xylem_trap("negative allocation size");
    }
    if ((uint64_t)bytes > (uint64_t)SIZE_MAX) {
        xylem_trap("allocation size overflow");
    }
    size_t n = (bytes == 0) ? 1 : (size_t)bytes;
    void *p = calloc(1, n);
    if (p == NULL) {
        xylem_trap("out of memory");
    }
    atomic_fetch_add_explicit(&g_live_allocs, 1, memory_order_relaxed);
    if (__builtin_expect(g_tls_trap_frame != NULL, 0)) {
        xy_trap_frame_add(g_tls_trap_frame, p);
    }
    return p;
}

void xylem_free(void *p) {
    if (p == NULL) {
        return;
    }
    if (__builtin_expect(g_tls_trap_frame != NULL, 0)) {
        xy_trap_frame_remove(g_tls_trap_frame, p);
    }
    int64_t prev = atomic_fetch_sub_explicit(&g_live_allocs, 1, memory_order_acq_rel);
    if (prev <= 0) {
        xylem_trap("double free detected");
    }
    free(p);
}

void xylem_check_leaks_if_enabled(void) {
    const char *env = getenv("XYLEM_CHECK_LEAKS");
    if (env != NULL && strcmp(env, "1") == 0) {
        int64_t la = atomic_load_explicit(&g_live_allocs, memory_order_acquire);
        int64_t lf = atomic_load_explicit(&g_live_files, memory_order_acquire);
        int64_t ls = atomic_load_explicit(&g_live_sync_objs, memory_order_acquire);
        if (la != 0 || lf != 0 || ls != 0) {
            fprintf(stderr,
                    "xylem leak check failed: live_allocs=%" PRId64 ", live_files=%" PRId64 ", live_sync_objs=%" PRId64 "\n",
                    la, lf, ls);
            fflush(stderr);
            abort();
        }
    }
}

/* ========================== Printing helpers ========================== */

void xylem_print_i64(int64_t val) {
    printf("%" PRId64 "\n", val);
}

void xylem_print_i32(int32_t val) {
    printf("%" PRId32 "\n", val);
}

void xylem_print_u32(uint32_t val) {
    printf("%" PRIu32 "\n", val);
}

void xylem_print_u64(uint64_t val) {
    printf("%" PRIu64 "\n", val);
}

void xylem_print_byte(uint8_t val) {
    printf("%u\n", (unsigned)val);
}

void xylem_print_f64(double val) {
    printf("%f\n", val);
}

void xylem_print_f32(float val) {
    printf("%f\n", (double)val);
}

/* ========================== Floating-point math shims ========================== */

double xylem_f64_sin(double x) { return sin(x); }
double xylem_f64_cos(double x) { return cos(x); }
double xylem_f64_tan(double x) { return tan(x); }
double xylem_f64_asin(double x) { return asin(x); }
double xylem_f64_acos(double x) { return acos(x); }
double xylem_f64_floor(double x) { return floor(x); }
double xylem_f64_ceil(double x) { return ceil(x); }
double xylem_f64_round(double x) { return round(x); }
double xylem_f64_exp(double x) { return exp(x); }
double xylem_f64_log(double x) { return log(x); }
/* `-0.0 == 0.0`, so no operation may tell them apart: adding 0.0 turns -0.0 into 0.0. */
double xylem_f64_atan2(double y, double x) { return atan2(y + 0.0, x + 0.0); }
double xylem_f64_pow(double a, double b) { return pow(a, b); }

float xylem_f32_sin(float x) { return sinf(x); }
float xylem_f32_cos(float x) { return cosf(x); }
float xylem_f32_tan(float x) { return tanf(x); }
float xylem_f32_asin(float x) { return asinf(x); }
float xylem_f32_acos(float x) { return acosf(x); }
float xylem_f32_floor(float x) { return floorf(x); }
float xylem_f32_ceil(float x) { return ceilf(x); }
float xylem_f32_round(float x) { return roundf(x); }
float xylem_f32_exp(float x) { return expf(x); }
float xylem_f32_log(float x) { return logf(x); }
float xylem_f32_atan2(float y, float x) { return atan2f(y + 0.0f, x + 0.0f); }
float xylem_f32_pow(float a, float b) { return powf(a, b); }

void xylem_print_bool(bool val) {
    printf("%s\n", val ? "True" : "False");
}

void xylem_print_char(uint32_t val) {
    if (val > 0x10FFFFu || (val >= 0xD800u && val <= 0xDFFFu)) {
        xylem_trap("invalid unicode scalar");
    }
    uint8_t utf8[5];
    size_t n = 0;
    if (val <= 0x7Fu) {
        utf8[0] = (uint8_t)val;
        n = 1;
    } else if (val <= 0x7FFu) {
        utf8[0] = (uint8_t)(0xC0u | (val >> 6));
        utf8[1] = (uint8_t)(0x80u | (val & 0x3Fu));
        n = 2;
    } else if (val <= 0xFFFFu) {
        utf8[0] = (uint8_t)(0xE0u | (val >> 12));
        utf8[1] = (uint8_t)(0x80u | ((val >> 6) & 0x3Fu));
        utf8[2] = (uint8_t)(0x80u | (val & 0x3Fu));
        n = 3;
    } else {
        utf8[0] = (uint8_t)(0xF0u | (val >> 18));
        utf8[1] = (uint8_t)(0x80u | ((val >> 12) & 0x3Fu));
        utf8[2] = (uint8_t)(0x80u | ((val >> 6) & 0x3Fu));
        utf8[3] = (uint8_t)(0x80u | (val & 0x3Fu));
        n = 4;
    }
    putchar('\'');
    (void)fwrite(utf8, 1, n, stdout);
    fputs("'\n", stdout);
}

void xylem_print_unit(void) {
    printf("()\n");
}

/* ========================== Valid UTF-8 String ========================== */

typedef struct XyString {
    int64_t len;
    uint8_t *data; /* Always NUL-terminated at data[len] */
    int64_t cap;   /* Content bytes `data` can hold, excluding the NUL (`cap >= len`) */
} XyString;

XyString *xylem_str_from_lit(const uint8_t *bytes, int64_t len) {
    if (len < 0 || len > INT64_MAX - 1) {
        xylem_trap("invalid string length");
    }
    XyString *s = (XyString *)xylem_alloc((int64_t)sizeof(XyString));
    uint8_t *buf = (uint8_t *)xylem_alloc(len + 1);
    if (len > 0 && bytes != NULL) {
        memcpy(buf, bytes, (size_t)len);
    }
    buf[len] = '\0';
    s->len = len;
    s->data = buf;
    s->cap = len;
    return s;
}

XyString *xylem_str_clone(const XyString *s) {
    return xylem_str_from_lit(s->data, s->len);
}

void xylem_str_free(XyString *s) {
    if (s == NULL) {
        return;
    }
    xylem_free(s->data);
    xylem_free(s);
}

int64_t xylem_str_len(const XyString *s) {
    return s->len;
}

/* Append `n` bytes to the uniquely owned `a` in place, growing geometrically so that repeated
   appends cost amortized O(n). `src` must not point into `a`. */
static void xylem_str_push_bytes(XyString *a, const uint8_t *src, int64_t n) {
    if (n <= 0) {
        return;
    }
    if (a->len > INT64_MAX - n - 1) {
        xylem_trap("string length overflow");
    }
    int64_t total = a->len + n;
    if (total > a->cap) {
        int64_t new_cap = (a->cap > (INT64_MAX - 1) / 2) ? total : a->cap * 2;
        if (new_cap < total) {
            new_cap = total;
        }
        if (new_cap < 16) {
            new_cap = 16;
        }
        uint8_t *buf = (uint8_t *)xylem_alloc(new_cap + 1);
        if (a->len > 0) {
            memcpy(buf, a->data, (size_t)a->len);
        }
        xylem_free(a->data);
        a->data = buf;
        a->cap = new_cap;
    }
    memcpy(a->data + a->len, src, (size_t)n);
    a->data[total] = '\0';
    a->len = total;
}

XyString *xylem_str_append(XyString *a, XyString *b) {
    xylem_str_push_bytes(a, b->data, b->len);
    xylem_str_free(b);
    return a;
}

XyString *xylem_str_append_slice(XyString *a, const uint8_t *ptr, int64_t len) {
    xylem_str_push_bytes(a, ptr, len);
    return a;
}

/* `cp` is a valid Unicode scalar (guaranteed by the `Char` type), so the encoding is valid UTF-8. */
XyString *xylem_str_push_char(XyString *a, uint32_t cp) {
    uint8_t b[4];
    int64_t n;
    if (cp <= 0x7FU) {
        b[0] = (uint8_t)cp;
        n = 1;
    } else if (cp <= 0x7FFU) {
        b[0] = (uint8_t)(0xC0U | (cp >> 6));
        b[1] = (uint8_t)(0x80U | (cp & 0x3FU));
        n = 2;
    } else if (cp <= 0xFFFFU) {
        b[0] = (uint8_t)(0xE0U | (cp >> 12));
        b[1] = (uint8_t)(0x80U | ((cp >> 6) & 0x3FU));
        b[2] = (uint8_t)(0x80U | (cp & 0x3FU));
        n = 3;
    } else {
        b[0] = (uint8_t)(0xF0U | (cp >> 18));
        b[1] = (uint8_t)(0x80U | ((cp >> 12) & 0x3FU));
        b[2] = (uint8_t)(0x80U | ((cp >> 6) & 0x3FU));
        b[3] = (uint8_t)(0x80U | (cp & 0x3FU));
        n = 4;
    }
    xylem_str_push_bytes(a, b, n);
    return a;
}

/* Decode the character starting at byte `off` of a valid UTF-8 view. Returns -1 when `off` is out of
   range or falls inside a multi-byte character. */
int32_t xylem_strslice_char_at(const uint8_t *p, int64_t len, int64_t off) {
    if (off < 0 || off >= len) {
        return -1;
    }
    uint32_t b0 = p[off];
    if (b0 < 0x80U) {
        return (int32_t)b0;
    }
    int64_t n = (b0 >= 0xF0U) ? 4 : (b0 >= 0xE0U) ? 3 : (b0 >= 0xC0U) ? 2 : 0;
    if (n == 0 || n > len - off) {
        return -1;
    }
    uint32_t cp = b0 & (0xFFU >> (n + 1));
    for (int64_t i = 1; i < n; i++) {
        cp = (cp << 6) | (p[off + i] & 0x3FU);
    }
    return (int32_t)cp;
}

__attribute__((format(printf, 1, 2)))
static XyString *xylem_str_format(const char *fmt, ...) {
    char stack_buf[128];
    va_list ap1;
    va_start(ap1, fmt);
    va_list ap2;
    va_copy(ap2, ap1);
    int n = vsnprintf(stack_buf, sizeof(stack_buf), fmt, ap1);
    va_end(ap1);
    if (n < 0) {
        va_end(ap2);
        xylem_trap("format error");
    }
    if ((size_t)n < sizeof(stack_buf)) {
        va_end(ap2);
        return xylem_str_from_lit((const uint8_t *)stack_buf, (int64_t)n);
    }
    int64_t need = xylem_checked_add_i64((int64_t)n, 1, "format buffer overflow");
    char *heap_buf = (char *)xylem_alloc(need);
    int n2 = vsnprintf(heap_buf, (size_t)need, fmt, ap2);
    va_end(ap2);
    if (n2 < 0 || n2 > n) {
        xylem_free(heap_buf);
        xylem_trap("format error");
    }
    XyString *s = xylem_str_from_lit((const uint8_t *)heap_buf, (int64_t)n2);
    xylem_free(heap_buf);
    return s;
}

XyString *xylem_str_from_int(int64_t n) {
    return xylem_str_format("%" PRId64, n);
}

bool xylem_str_eq(const XyString *a, const XyString *b) {
    if (a->len != b->len) {
        return false;
    }
    if (a->len == 0) {
        return true;
    }
    return memcmp(a->data, b->data, (size_t)a->len) == 0;
}

/* Returns Ordering tag: LT=0, EQ=1, GT=2. */
int32_t xylem_str_cmp(const XyString *a, const XyString *b) {
    int64_t min_len = (a->len < b->len) ? a->len : b->len;
    if (min_len > 0) {
        int c = memcmp(a->data, b->data, (size_t)min_len);
        if (c < 0) return 0;
        if (c > 0) return 2;
    }
    if (a->len < b->len) return 0;
    if (a->len > b->len) return 2;
    return 1;
}

uint8_t xylem_str_byte_at(const XyString *s, int64_t idx) {
    if (idx < 0 || idx >= s->len) {
        xylem_trap("index out of bounds");
    }
    return s->data[idx];
}

void xylem_print_str(const XyString *s) {
    if (s->len > 0) {
        (void)fwrite(s->data, 1, (size_t)s->len, stdout);
    }
    putchar('\n');
    fflush(stdout);
}

/* Strict RFC 3629 UTF-8 validator: returns -1 if valid, else byte offset of first bad sequence. */
static int64_t xylem_utf8_validate(const uint8_t *bytes, int64_t len) {
    int64_t i = 0;
    while (i < len) {
        uint8_t b0 = bytes[i];
        if (b0 <= 0x7F) {
            i += 1;
        } else if (b0 >= 0xC2 && b0 <= 0xDF) {
            if (i + 1 >= len) return i;
            uint8_t b1 = bytes[i + 1];
            if (b1 < 0x80 || b1 > 0xBF) return i;
            i += 2;
        } else if (b0 >= 0xE0 && b0 <= 0xEF) {
            if (i + 2 >= len) return i;
            uint8_t b1 = bytes[i + 1];
            uint8_t b2 = bytes[i + 2];
            bool b1_ok;
            if (b0 == 0xE0) b1_ok = (b1 >= 0xA0 && b1 <= 0xBF);
            else if (b0 == 0xED) b1_ok = (b1 >= 0x80 && b1 <= 0x9F);
            else b1_ok = (b1 >= 0x80 && b1 <= 0xBF);
            if (!b1_ok || b2 < 0x80 || b2 > 0xBF) return i;
            i += 3;
        } else if (b0 >= 0xF0 && b0 <= 0xF4) {
            if (i + 3 >= len) return i;
            uint8_t b1 = bytes[i + 1];
            uint8_t b2 = bytes[i + 2];
            uint8_t b3 = bytes[i + 3];
            bool b1_ok;
            if (b0 == 0xF0) b1_ok = (b1 >= 0x90 && b1 <= 0xBF);
            else if (b0 == 0xF4) b1_ok = (b1 >= 0x80 && b1 <= 0x8F);
            else b1_ok = (b1 >= 0x80 && b1 <= 0xBF);
            if (!b1_ok || b2 < 0x80 || b2 > 0xBF || b3 < 0x80 || b3 > 0xBF) return i;
            i += 4;
        } else {
            return i;
        }
    }
    return -1;
}

/* ========================== Contiguous Owned Array ========================== */

typedef struct XyArray {
    int64_t len;
    int64_t cap;
    int64_t elem_size;
    uint8_t *data;
} XyArray;

/* ABI layout statically verified against inline `{ i64, i64, i64, ptr }` GEPs in `Xylem/Pure/LlvmEmit.lean`. */
_Static_assert(offsetof(XyArray, len) == 0, "XyArray.len must be at offset 0");
_Static_assert(offsetof(XyArray, cap) == 8, "XyArray.cap must be at offset 8");
_Static_assert(offsetof(XyArray, elem_size) == 16, "XyArray.elem_size must be at offset 16");
_Static_assert(offsetof(XyArray, data) == 24, "XyArray.data must be at offset 24");
_Static_assert(sizeof(XyArray) == 32, "XyArray size must be 32 bytes");

XyArray *xylem_arr_new(int64_t elem_size, int64_t init_cap) {
    if (elem_size <= 0) {
        elem_size = 1;
    }
    if (init_cap < 0) {
        xylem_trap("negative array capacity");
    }
    XyArray *a = (XyArray *)xylem_alloc((int64_t)sizeof(XyArray));
    a->len = 0;
    a->cap = init_cap;
    a->elem_size = elem_size;
    if (a->cap > 0) {
        int64_t byte_size = xylem_checked_mul_i64(a->cap, elem_size, "array allocation overflow");
        a->data = (uint8_t *)xylem_alloc(byte_size);
    } else {
        a->data = NULL;
    }
    return a;
}

XyArray *xylem_arr_new_filled_zero(int64_t elem_size, int64_t len) {
    XyArray *a = xylem_arr_new(elem_size, len);
    a->len = len;
    return a;
}

int64_t xylem_arr_len(const XyArray *a) {
    return a->len;
}

void *xylem_arr_slot_ptr(const XyArray *a, int64_t idx) {
    if (idx < 0 || idx >= a->len) {
        xylem_trap("index out of bounds");
    }
    return (void *)(a->data + (size_t)idx * (size_t)a->elem_size);
}

static void xylem_arr_ensure_cap(XyArray *a, int64_t needed) {
    if (needed < 0) {
        xylem_trap("array capacity overflow");
    }
    if (needed <= a->cap) {
        return;
    }
    int64_t new_cap = (a->cap == 0) ? 4 : a->cap;
    while (new_cap < needed) {
        if (new_cap > INT64_MAX / 2) {
            new_cap = needed;
            break;
        }
        new_cap *= 2;
    }
    int64_t byte_size = xylem_checked_mul_i64(new_cap, a->elem_size, "array capacity overflow");
    uint8_t *new_data = (uint8_t *)xylem_alloc(byte_size);
    if (a->len > 0 && a->data != NULL) {
        int64_t copy_bytes = xylem_checked_mul_i64(a->len, a->elem_size, "array copy overflow");
        memcpy(new_data, a->data, (size_t)copy_bytes);
    }
    xylem_free(a->data);
    a->data = new_data;
    a->cap = new_cap;
}

void *xylem_arr_push_slot(XyArray *a) {
    int64_t next_len = xylem_checked_add_i64(a->len, 1, "array length overflow");
    xylem_arr_ensure_cap(a, next_len);
    void *slot = (void *)(a->data + (size_t)a->len * (size_t)a->elem_size);
    a->len = next_len;
    return slot;
}

void *xylem_arr_pop_slot(XyArray *a) {
    if (a->len <= 0) {
        return NULL;
    }
    a->len -= 1;
    return (void *)(a->data + (size_t)a->len * (size_t)a->elem_size);
}

void xylem_arr_swap(XyArray *a, int64_t i, int64_t j) {
    if (i < 0 || i >= a->len || j < 0 || j >= a->len) {
        xylem_trap("index out of bounds");
    }
    if (i == j) {
        return;
    }
    uint8_t *pi = a->data + (size_t)i * (size_t)a->elem_size;
    uint8_t *pj = a->data + (size_t)j * (size_t)a->elem_size;
    for (int64_t k = 0; k < a->elem_size; k++) {
        uint8_t tmp = pi[k];
        pi[k] = pj[k];
        pj[k] = tmp;
    }
}

void xylem_arr_free(XyArray *a) {
    if (a == NULL) {
        return;
    }
    xylem_free(a->data);
    xylem_free(a);
}

/* ========================== Stage 6: Zero-Copy Slices, StrSlice, & Decoupled FFI Views ========================== */

typedef struct XySliceView {
    void *ptr;
    int64_t len;
} XySliceView;

static _Alignas(16) uint8_t xylem_empty_buf_sentinel[16] = {0};

void *xylem_empty_buf_ptr(void) {
    return (void *)xylem_empty_buf_sentinel;
}

void *xylem_arr_data_ptr(const XyArray *a) {
    if (a->len == 0 || a->data == NULL) {
        return (void *)xylem_empty_buf_sentinel;
    }
    return (void *)a->data;
}

void *xylem_str_data_ptr(const XyString *s) {
    if (s->len == 0 || s->data == NULL) {
        return (void *)xylem_empty_buf_sentinel;
    }
    return (void *)s->data;
}

bool xylem_utf8_is_boundary(const uint8_t *data, int64_t len, int64_t off) {
    if (off < 0 || off > len) {
        return false;
    }
    if (off == 0 || off == len) {
        return true;
    }
    return (data[off] & 0xC0U) != 0x80U;
}

bool xylem_strslice_eq(const uint8_t *p1, int64_t l1, const uint8_t *p2, int64_t l2) {
    if (l1 != l2) {
        return false;
    }
    if (l1 == 0) {
        return true;
    }
    return memcmp(p1, p2, (size_t)l1) == 0;
}

int32_t xylem_strslice_cmp(const uint8_t *p1, int64_t l1, const uint8_t *p2, int64_t l2) {
    int64_t min_len = (l1 < l2) ? l1 : l2;
    if (min_len > 0) {
        int c = memcmp(p1, p2, (size_t)min_len);
        if (c < 0) return 0; /* LT */
        if (c > 0) return 2; /* GT */
    }
    if (l1 < l2) return 0;
    if (l1 > l2) return 2;
    return 1; /* EQ */
}

XyString *xylem_strslice_to_string(const uint8_t *ptr, int64_t len) {
    return xylem_str_from_lit(ptr, len);
}

XyArray *xylem_arr_append(XyArray *dst, XyArray *src) {
    if (src->len > 0) {
        int64_t total = xylem_checked_add_i64(dst->len, src->len, "array length overflow");
        xylem_arr_ensure_cap(dst, total);
        int64_t src_bytes = xylem_checked_mul_i64(src->len, src->elem_size, "array copy overflow");
        memcpy(dst->data + (size_t)dst->len * (size_t)dst->elem_size,
               src->data,
               (size_t)src_bytes);
        dst->len = total;
    }
    xylem_arr_free(src);
    return dst;
}

XyArray *xylem_arr_append_slice_raw(XyArray *dst, const void *src_ptr, int64_t src_len) {
    if (src_len > 0) {
        int64_t total = xylem_checked_add_i64(dst->len, src_len, "array length overflow");
        xylem_arr_ensure_cap(dst, total);
        int64_t src_bytes = xylem_checked_mul_i64(src_len, dst->elem_size, "array copy overflow");
        memcpy(dst->data + (size_t)dst->len * (size_t)dst->elem_size,
               src_ptr,
               (size_t)src_bytes);
        dst->len = total;
    }
    return dst;
}

int64_t xylem_arr_ensure_extra(XyArray *dst, int64_t extra) {
    int64_t old_len = dst->len;
    if (extra > 0) {
        int64_t total = xylem_checked_add_i64(old_len, extra, "array length overflow");
        xylem_arr_ensure_cap(dst, total);
    }
    return old_len;
}

void xylem_arr_set_len(XyArray *dst, int64_t new_len) {
    dst->len = new_len;
}

XyArray *xylem_arr_from_raw_bytes(const uint8_t *src, int64_t len) {
    XyArray *arr = xylem_arr_new(1, len);
    if (len > 0 && src != NULL) {
        memcpy(arr->data, src, (size_t)len);
        arr->len = len;
    }
    return arr;
}

XyArray *xylem_arr_clone_raw(const XyArray *src) {
    XyArray *dst = xylem_arr_new(src->elem_size, src->len);
    if (src->len > 0 && src->data != NULL) {
        memcpy(dst->data, src->data, (size_t)src->len * (size_t)src->elem_size);
        dst->len = src->len;
    }
    return dst;
}

XyString *xylem_str_from_utf8_arr(XyArray *arr, int64_t *out_err_idx) {
    int64_t bad = xylem_utf8_validate(arr->data, arr->len);
    if (bad >= 0) {
        *out_err_idx = bad;
        xylem_arr_free(arr);
        return NULL;
    }
    *out_err_idx = -1;
    XyString *s = xylem_str_from_lit(arr->data, arr->len);
    xylem_arr_free(arr);
    return s;
}

static bool xylem_buf_append(uint8_t **buf, int64_t *len, int64_t *cap, const uint8_t *src, size_t n);

/* WHATWG / Unicode Standard maximal-subpart lossy UTF-8 decoder (borrows `arr`, replaces invalid bytes with U+FFFD). */
XyString *xylem_str_from_utf8_lossy(const XyArray *arr) {
    const uint8_t *p = (const uint8_t *)arr->data;
    int64_t n = arr->len;
    if (n <= 0) {
        return xylem_str_from_lit((const uint8_t *)"", 0);
    }
    /* Fast path: if already valid UTF-8, copy directly in one pass! */
    if (xylem_utf8_validate(p, n) < 0) {
        return xylem_str_from_lit(p, n);
    }
    uint8_t *out = NULL;
    int64_t olen = 0, ocap = 0;
    static const uint8_t k_fffd[3] = { 0xEF, 0xBF, 0xBD };
    int64_t i = 0;
    while (i < n) {
        uint8_t b0 = p[i];
        if (b0 < 0x80) {
            xylem_buf_append(&out, &olen, &ocap, &b0, 1);
            i += 1;
        } else if (b0 >= 0xC2 && b0 <= 0xDF) {
            if (i + 1 < n && (p[i + 1] & 0xC0) == 0x80) {
                xylem_buf_append(&out, &olen, &ocap, p + i, 2);
                i += 2;
            } else {
                xylem_buf_append(&out, &olen, &ocap, k_fffd, 3);
                i += 1;
            }
        } else if (b0 >= 0xE0 && b0 <= 0xEF) {
            bool valid_b1 = (i + 1 < n) && (
                (b0 == 0xE0 && p[i + 1] >= 0xA0 && p[i + 1] <= 0xBF) ||
                (b0 == 0xED && p[i + 1] >= 0x80 && p[i + 1] <= 0x9F) ||
                (b0 != 0xE0 && b0 != 0xED && (p[i + 1] & 0xC0) == 0x80));
            if (valid_b1) {
                if (i + 2 < n && (p[i + 2] & 0xC0) == 0x80) {
                    xylem_buf_append(&out, &olen, &ocap, p + i, 3);
                    i += 3;
                } else {
                    xylem_buf_append(&out, &olen, &ocap, k_fffd, 3);
                    i += 2;
                }
            } else {
                xylem_buf_append(&out, &olen, &ocap, k_fffd, 3);
                i += 1;
            }
        } else if (b0 >= 0xF0 && b0 <= 0xF4) {
            bool valid_b1 = (i + 1 < n) && (
                (b0 == 0xF0 && p[i + 1] >= 0x90 && p[i + 1] <= 0xBF) ||
                (b0 == 0xF4 && p[i + 1] >= 0x80 && p[i + 1] <= 0x8F) ||
                (b0 >= 0xF1 && b0 <= 0xF3 && (p[i + 1] & 0xC0) == 0x80));
            if (valid_b1) {
                if (i + 2 < n && (p[i + 2] & 0xC0) == 0x80) {
                    if (i + 3 < n && (p[i + 3] & 0xC0) == 0x80) {
                        xylem_buf_append(&out, &olen, &ocap, p + i, 4);
                        i += 4;
                    } else {
                        xylem_buf_append(&out, &olen, &ocap, k_fffd, 3);
                        i += 3;
                    }
                } else {
                    xylem_buf_append(&out, &olen, &ocap, k_fffd, 3);
                    i += 2;
                }
            } else {
                xylem_buf_append(&out, &olen, &ocap, k_fffd, 3);
                i += 1;
            }
        } else {
            xylem_buf_append(&out, &olen, &ocap, k_fffd, 3);
            i += 1;
        }
    }
    XyString *s = xylem_str_from_lit(out ? out : (const uint8_t *)"", olen);
    xylem_free(out);
    return s;
}

/* ========================== Slab-Backed Arena (Stage 5: 8B Packed 32/32 Handles) ========================== */

#define XY_ARENA_SLAB_ELEMS 64
#define XY_ARENA_MAX_LEN 0x100000000LL /* 2^32 items (indices 0..0xFFFFFFFF) */

typedef struct XyArena {
    uint32_t uid;
    int64_t len;
    int64_t elem_size;
    int64_t slab_count;
    int64_t slab_cap;
    uint8_t **slabs;
} XyArena;

static XyArena *xylem_arena_with_uid(int64_t elem_size, uint32_t uid) {
    if (elem_size <= 0) {
        elem_size = 1;
    }
    XyArena *a = (XyArena *)xylem_alloc((int64_t)sizeof(XyArena));
    a->uid = uid;
    a->len = 0;
    a->elem_size = elem_size;
    a->slab_count = 0;
    a->slab_cap = 0;
    a->slabs = NULL;
    return a;
}

XyArena *xylem_arena_new(int64_t elem_size) {
    return xylem_arena_with_uid(elem_size, xylem_next_arena_uid());
}

/* Like slot map copies, an arena copy must not advance the ID sequence. */
XyArena *xylem_arena_clone_shell(const XyArena *src) {
    return xylem_arena_with_uid(src->elem_size, src->uid);
}

uint32_t xylem_arena_uid(const XyArena *a) {
    return a->uid;
}

int64_t xylem_arena_len(const XyArena *a) {
    return a->len;
}

void *xylem_arena_alloc_slot(XyArena *a, uint64_t *out_packed_id) {
    if (a->len >= XY_ARENA_MAX_LEN) {
        xylem_trap("arena index overflow");
    }
    int64_t id = a->len;
    int64_t slab_idx = id / XY_ARENA_SLAB_ELEMS;
    int64_t offset = id % XY_ARENA_SLAB_ELEMS;
    if (slab_idx >= a->slab_count) {
        if (a->slab_count >= a->slab_cap) {
            int64_t new_cap;
            if (a->slab_cap == 0) {
                new_cap = 4;
            } else if (a->slab_cap > INT64_MAX / 2) {
                xylem_trap("arena slab table overflow");
            } else {
                new_cap = a->slab_cap * 2;
            }
            int64_t table_bytes = xylem_checked_mul_i64(new_cap, (int64_t)sizeof(uint8_t *), "arena slab table overflow");
            uint8_t **new_slabs = (uint8_t **)xylem_alloc(table_bytes);
            if (a->slab_count > 0 && a->slabs != NULL) {
                memcpy(new_slabs, a->slabs, (size_t)a->slab_count * sizeof(uint8_t *));
            }
            xylem_free(a->slabs);
            a->slabs = new_slabs;
            a->slab_cap = new_cap;
        }
        int64_t slab_bytes = xylem_checked_mul_i64(XY_ARENA_SLAB_ELEMS, a->elem_size, "arena slab overflow");
        a->slabs[a->slab_count] = (uint8_t *)xylem_alloc(slab_bytes);
        a->slab_count += 1;
    }
    a->len += 1;
    *out_packed_id = ((uint64_t)a->uid << 32) | (uint64_t)(uint32_t)id;
    return (void *)(a->slabs[slab_idx] + (size_t)offset * (size_t)a->elem_size);
}

void *xylem_arena_slot_ptr(const XyArena *a, int64_t idx) {
    if (idx < 0 || idx >= a->len) {
        xylem_trap("index out of bounds");
    }
    int64_t slab_idx = idx / XY_ARENA_SLAB_ELEMS;
    int64_t offset = idx % XY_ARENA_SLAB_ELEMS;
    return (void *)(a->slabs[slab_idx] + (size_t)offset * (size_t)a->elem_size);
}

void *xylem_arena_slot_ptr_checked(const XyArena *a, uint64_t packed_id) {
    uint32_t id_uid = (uint32_t)(packed_id >> 32);
    uint32_t idx = (uint32_t)(packed_id & 0xFFFFFFFFULL);
    if (id_uid != a->uid || (int64_t)idx >= a->len) {
        xylem_trap("invalid handle");
    }
    int64_t slab_idx = (int64_t)idx / XY_ARENA_SLAB_ELEMS;
    int64_t offset = (int64_t)idx % XY_ARENA_SLAB_ELEMS;
    return (void *)(a->slabs[slab_idx] + (size_t)offset * (size_t)a->elem_size);
}

void *xylem_arena_try_slot_ptr(const XyArena *a, uint64_t packed_id) {
    uint32_t id_uid = (uint32_t)(packed_id >> 32);
    uint32_t idx = (uint32_t)(packed_id & 0xFFFFFFFFULL);
    if (id_uid != a->uid || (int64_t)idx >= a->len) {
        return NULL;
    }
    int64_t slab_idx = (int64_t)idx / XY_ARENA_SLAB_ELEMS;
    int64_t offset = (int64_t)idx % XY_ARENA_SLAB_ELEMS;
    return (void *)(a->slabs[slab_idx] + (size_t)offset * (size_t)a->elem_size);
}

/* The item after `prev`, or the first one when `prev` is NULL. Nothing ever leaves an arena, so that is
 * simply the next index. An ID from another arena finds nothing. */
bool xylem_arena_next(const XyArena *a, const uint64_t *prev, uint64_t *out) {
    if (prev != NULL && (uint32_t)(*prev >> 32) != a->uid) {
        return false;
    }
    int64_t idx = prev == NULL ? 0 : (int64_t)(*prev & 0xFFFFFFFFULL) + 1;
    if (idx >= a->len) {
        return false;
    }
    *out = ((uint64_t)a->uid << 32) | (uint64_t)idx;
    return true;
}

void xylem_arena_free(XyArena *a) {
    if (a == NULL) {
        return;
    }
    for (int64_t i = 0; i < a->slab_count; i++) {
        xylem_free(a->slabs[i]);
    }
    xylem_free(a->slabs);
    xylem_free(a);
}

/* ========================== Stage 5: FIFO Ring Buffer Helper for SlotMaps ========================== */

static void xylem_fifo_push_u32(uint32_t **q, int64_t *head, int64_t *len, int64_t *cap, uint32_t val, const char *err_msg) {
    if (*len >= *cap) {
        int64_t old_cap = *cap;
        int64_t new_cap = (old_cap == 0) ? 8 : (old_cap > INT64_MAX / 2 ? (xylem_trap(err_msg), 0) : old_cap * 2);
        uint32_t *nq = (uint32_t *)xylem_alloc(xylem_checked_mul_i64(new_cap, (int64_t)sizeof(uint32_t), err_msg));
        if (*len > 0 && *q != NULL) {
            int64_t first = old_cap - *head;
            if (first > *len) {
                first = *len;
            }
            memcpy(nq, *q + *head, (size_t)first * sizeof(uint32_t));
            int64_t rem = *len - first;
            if (rem > 0) {
                memcpy(nq + first, *q, (size_t)rem * sizeof(uint32_t));
            }
        }
        xylem_free(*q);
        *q = nq;
        *head = 0;
        *cap = new_cap;
    }
    int64_t tail = (*head + *len) % *cap;
    (*q)[tail] = val;
    *len += 1;
}

/* Index of the first live slot at or after `start`, or -1. `occupied` holds only 0 and 1. */
static int64_t xylem_next_live_slot(const uint8_t *occupied, int64_t used, int64_t start) {
    if (start >= used) {
        return -1;
    }
    if (occupied[start] != 0) {
        return start; /* skips the search on dense maps */
    }
    const uint8_t *hit = (const uint8_t *)memchr(occupied + start, 1, (size_t)(used - start));
    return hit == NULL ? -1 : (int64_t)(hit - occupied);
}

static uint32_t xylem_fifo_pop_u32(uint32_t *q, int64_t *head, int64_t *len, int64_t cap) {
    uint32_t val = q[*head];
    *head = (*head + 1) % cap;
    *len -= 1;
    return val;
}

/* ========================== Stage 5: Generational SlotMap (16B Handles, 4B gens, FIFO, Retirement) ========================== */

#define XY_SLOTMAP_MAX_CAP 0x100000000LL /* 2^32 slots (indices 0..0xFFFFFFFF) */

typedef struct XySlotMap {
    uint64_t uid;
    int64_t elem_size;
    int64_t len;       /* live count */
    int64_t used;      /* high-water mark of ever-allocated slots */
    int64_t cap;       /* allocated slot capacity */
    uint32_t *gens;    /* 4B per-slot generation counter */
    uint8_t *occupied; /* 1 if live, 0 if free/retired */
    uint8_t *data;     /* contiguous elem storage */
    uint32_t *free_queue;
    int64_t free_head;
    int64_t free_len;
    int64_t free_cap;
} XySlotMap;

XySlotMap *xylem_slotmap_new(int64_t elem_size) {
    if (elem_size <= 0) {
        elem_size = 1;
    }
    XySlotMap *sm = (XySlotMap *)xylem_alloc((int64_t)sizeof(XySlotMap));
    sm->uid = xylem_next_uid();
    sm->elem_size = elem_size;
    sm->len = 0;
    sm->used = 0;
    sm->cap = 0;
    sm->gens = NULL;
    sm->occupied = NULL;
    sm->data = NULL;
    sm->free_queue = NULL;
    sm->free_head = 0;
    sm->free_len = 0;
    sm->free_cap = 0;
    return sm;
}

uint64_t xylem_slotmap_uid(const XySlotMap *sm) {
    return sm->uid;
}

int64_t xylem_slotmap_len(const XySlotMap *sm) {
    return sm->len;
}

int64_t xylem_slotmap_cap(const XySlotMap *sm) {
    return sm->cap;
}

bool xylem_slotmap_slot_occupied(const XySlotMap *sm, int64_t idx) {
    if (idx < 0 || idx >= sm->cap) {
        return false;
    }
    return sm->occupied[idx] != 0;
}

void *xylem_slotmap_slot_ptr_raw(const XySlotMap *sm, int64_t idx) {
    return (void *)(sm->data + (size_t)idx * (size_t)sm->elem_size);
}

void *xylem_slotmap_insert_slot(XySlotMap *sm, uint32_t *out_idx, uint32_t *out_gen) {
    uint32_t idx;
    if (sm->free_len > 0) {
        idx = xylem_fifo_pop_u32(sm->free_queue, &sm->free_head, &sm->free_len, sm->free_cap);
    } else {
        if (sm->used >= sm->cap) {
            if (sm->cap >= XY_SLOTMAP_MAX_CAP) {
                xylem_trap("slotmap capacity overflow");
            }
            int64_t old_cap = sm->cap;
            int64_t new_cap = (old_cap == 0) ? 8 : (old_cap > XY_SLOTMAP_MAX_CAP / 2 ? XY_SLOTMAP_MAX_CAP : old_cap * 2);
            uint32_t *ngens = (uint32_t *)xylem_alloc(xylem_checked_mul_i64(new_cap, (int64_t)sizeof(uint32_t), "slotmap gens overflow"));
            uint8_t *nocc = (uint8_t *)xylem_alloc(new_cap);
            uint8_t *ndata = (uint8_t *)xylem_alloc(xylem_checked_mul_i64(new_cap, sm->elem_size, "slotmap data overflow"));
            if (old_cap > 0) {
                memcpy(ngens, sm->gens, (size_t)old_cap * sizeof(uint32_t));
                memcpy(nocc, sm->occupied, (size_t)old_cap);
                memcpy(ndata, sm->data, (size_t)old_cap * (size_t)sm->elem_size);
            }
            xylem_free(sm->gens);
            xylem_free(sm->occupied);
            xylem_free(sm->data);
            sm->gens = ngens;
            sm->occupied = nocc;
            sm->data = ndata;
            sm->cap = new_cap;
        }
        idx = (uint32_t)sm->used;
        sm->used += 1;
    }
    sm->occupied[idx] = 1;
    sm->len += 1;
    *out_idx = idx;
    *out_gen = sm->gens[idx];
    return (void *)(sm->data + (size_t)idx * (size_t)sm->elem_size);
}

void *xylem_slotmap_try_slot_ptr(const XySlotMap *sm, uint64_t id_uid, uint32_t idx, uint32_t gen) {
    if (id_uid != sm->uid || (int64_t)idx >= sm->cap) {
        return NULL;
    }
    if (sm->occupied[idx] == 0 || sm->gens[idx] != gen) {
        return NULL;
    }
    return (void *)(sm->data + (size_t)idx * (size_t)sm->elem_size);
}

/* Matches the LLVM layout of `SlotId`: { i64 uid, i32 gen, i32 idx }. */
typedef struct XySlotId {
    uint64_t uid;
    uint32_t gen;
    uint32_t idx;
} XySlotId;

/* The live slot after `prev`, or the first one when `prev` is NULL. Only the index of `prev` counts,
 * so a slot removed mid-loop still marks its place. An ID from another map finds nothing. */
bool xylem_slotmap_next(const XySlotMap *sm, const XySlotId *prev, XySlotId *out) {
    if (prev != NULL && prev->uid != sm->uid) {
        return false;
    }
    int64_t idx = xylem_next_live_slot(sm->occupied, sm->used, prev == NULL ? 0 : (int64_t)prev->idx + 1);
    if (idx < 0) {
        return false;
    }
    out->uid = sm->uid;
    out->gen = sm->gens[idx];
    out->idx = (uint32_t)idx;
    return true;
}

bool xylem_slotmap_remove_slot(XySlotMap *sm, uint64_t id_uid, uint32_t idx, uint32_t gen, void *out_elem) {
    if (id_uid != sm->uid || (int64_t)idx >= sm->cap) {
        return false;
    }
    if (sm->occupied[idx] == 0 || sm->gens[idx] != gen) {
        return false;
    }
    memcpy(out_elem, sm->data + (size_t)idx * (size_t)sm->elem_size, (size_t)sm->elem_size);
    sm->occupied[idx] = 0;
    sm->len -= 1;
    /* Stage 5 deterministic slot retirement on generation overflow: never wrap or crash! */
    if (sm->gens[idx] < UINT32_MAX) {
        sm->gens[idx] += 1;
        xylem_fifo_push_u32(&sm->free_queue, &sm->free_head, &sm->free_len, &sm->free_cap, idx, "slotmap freelist overflow");
    }
    return true;
}

XySlotMap *xylem_slotmap_clone_shell(const XySlotMap *src) {
    XySlotMap *dst = (XySlotMap *)xylem_alloc((int64_t)sizeof(XySlotMap));
    dst->uid = src->uid;
    dst->elem_size = src->elem_size;
    dst->len = src->len;
    dst->used = src->used;
    dst->cap = src->cap;
    dst->free_head = src->free_head;
    dst->free_len = src->free_len;
    dst->free_cap = src->free_cap;
    if (src->cap > 0) {
        dst->gens = (uint32_t *)xylem_alloc(xylem_checked_mul_i64(src->cap, (int64_t)sizeof(uint32_t), "slotmap clone gens overflow"));
        dst->occupied = (uint8_t *)xylem_alloc(src->cap);
        dst->data = (uint8_t *)xylem_alloc(xylem_checked_mul_i64(src->cap, src->elem_size, "slotmap clone data overflow"));
        memcpy(dst->gens, src->gens, (size_t)src->cap * sizeof(uint32_t));
        memcpy(dst->occupied, src->occupied, (size_t)src->cap);
        memcpy(dst->data, src->data, (size_t)src->cap * (size_t)src->elem_size);
    }
    if (src->free_cap > 0) {
        dst->free_queue = (uint32_t *)xylem_alloc(xylem_checked_mul_i64(src->free_cap, (int64_t)sizeof(uint32_t), "slotmap clone freelist overflow"));
        memcpy(dst->free_queue, src->free_queue, (size_t)src->free_cap * sizeof(uint32_t));
    }
    return dst;
}

void xylem_slotmap_free(XySlotMap *sm) {
    if (sm == NULL) {
        return;
    }
    xylem_free(sm->gens);
    xylem_free(sm->occupied);
    xylem_free(sm->data);
    xylem_free(sm->free_queue);
    xylem_free(sm);
}

/* ========================== Stage 5: Opt-In 8B CompactSlotMap (16/24/24 Packed, FIFO, Retirement) ========================== */

#define XY_CSLOTMAP_MAX_CAP 0x1000000LL /* 2^24 slots (indices 0..0xFFFFFF) */
#define XY_CSLOTMAP_GEN_MAX 0xFFFFFFU   /* 24-bit generation counter */

typedef struct XyCompactSlotMap {
    uint16_t uid;
    int64_t elem_size;
    int64_t len;
    int64_t used;
    int64_t cap;
    uint32_t *gens;    /* 24-bit generation in 4B slot */
    uint8_t *occupied;
    uint8_t *data;
    uint32_t *free_queue;
    int64_t free_head;
    int64_t free_len;
    int64_t free_cap;
} XyCompactSlotMap;

XyCompactSlotMap *xylem_cslotmap_new(int64_t elem_size) {
    if (elem_size <= 0) {
        elem_size = 1;
    }
    XyCompactSlotMap *sm = (XyCompactSlotMap *)xylem_alloc((int64_t)sizeof(XyCompactSlotMap));
    sm->uid = xylem_next_compact_uid();
    sm->elem_size = elem_size;
    sm->len = 0;
    sm->used = 0;
    sm->cap = 0;
    sm->gens = NULL;
    sm->occupied = NULL;
    sm->data = NULL;
    sm->free_queue = NULL;
    sm->free_head = 0;
    sm->free_len = 0;
    sm->free_cap = 0;
    return sm;
}

int64_t xylem_cslotmap_len(const XyCompactSlotMap *sm) {
    return sm->len;
}

uint64_t xylem_cslotmap_uid(const XyCompactSlotMap *sm) {
    return (uint64_t)sm->uid;
}

int64_t xylem_cslotmap_cap(const XyCompactSlotMap *sm) {
    return sm->cap;
}

bool xylem_cslotmap_slot_occupied(const XyCompactSlotMap *sm, int64_t idx) {
    if (idx < 0 || idx >= sm->cap) {
        return false;
    }
    return sm->occupied[idx] != 0;
}

void *xylem_cslotmap_slot_ptr_raw(const XyCompactSlotMap *sm, int64_t idx) {
    return (void *)(sm->data + (size_t)idx * (size_t)sm->elem_size);
}

void *xylem_cslotmap_insert_slot(XyCompactSlotMap *sm, uint64_t *out_packed_id) {
    uint32_t idx;
    if (sm->free_len > 0) {
        idx = xylem_fifo_pop_u32(sm->free_queue, &sm->free_head, &sm->free_len, sm->free_cap);
    } else {
        if (sm->used >= sm->cap) {
            if (sm->cap >= XY_CSLOTMAP_MAX_CAP) {
                xylem_trap("compact slotmap capacity overflow");
            }
            int64_t old_cap = sm->cap;
            int64_t new_cap = (old_cap == 0) ? 8 : (old_cap > XY_CSLOTMAP_MAX_CAP / 2 ? XY_CSLOTMAP_MAX_CAP : old_cap * 2);
            uint32_t *ngens = (uint32_t *)xylem_alloc(xylem_checked_mul_i64(new_cap, (int64_t)sizeof(uint32_t), "compact slotmap gens overflow"));
            uint8_t *nocc = (uint8_t *)xylem_alloc(new_cap);
            uint8_t *ndata = (uint8_t *)xylem_alloc(xylem_checked_mul_i64(new_cap, sm->elem_size, "compact slotmap data overflow"));
            if (old_cap > 0) {
                memcpy(ngens, sm->gens, (size_t)old_cap * sizeof(uint32_t));
                memcpy(nocc, sm->occupied, (size_t)old_cap);
                memcpy(ndata, sm->data, (size_t)old_cap * (size_t)sm->elem_size);
            }
            xylem_free(sm->gens);
            xylem_free(sm->occupied);
            xylem_free(sm->data);
            sm->gens = ngens;
            sm->occupied = nocc;
            sm->data = ndata;
            sm->cap = new_cap;
        }
        idx = (uint32_t)sm->used;
        sm->used += 1;
    }
    sm->occupied[idx] = 1;
    sm->len += 1;
    uint32_t gen = sm->gens[idx];
    *out_packed_id = ((uint64_t)sm->uid << 48) | ((uint64_t)(gen & 0xFFFFFFU) << 24) | (uint64_t)(idx & 0xFFFFFFU);
    return (void *)(sm->data + (size_t)idx * (size_t)sm->elem_size);
}

void *xylem_cslotmap_try_slot_ptr(const XyCompactSlotMap *sm, uint64_t packed_id) {
    uint16_t id_uid = (uint16_t)(packed_id >> 48);
    uint32_t gen = (uint32_t)((packed_id >> 24) & 0xFFFFFFULL);
    uint32_t idx = (uint32_t)(packed_id & 0xFFFFFFULL);
    if (id_uid != sm->uid || (int64_t)idx >= sm->cap) {
        return NULL;
    }
    if (sm->occupied[idx] == 0 || sm->gens[idx] != gen) {
        return NULL;
    }
    return (void *)(sm->data + (size_t)idx * (size_t)sm->elem_size);
}

/* As `xylem_slotmap_next`, for packed IDs. */
bool xylem_cslotmap_next(const XyCompactSlotMap *sm, const uint64_t *prev, uint64_t *out) {
    if (prev != NULL && (uint16_t)(*prev >> 48) != sm->uid) {
        return false;
    }
    int64_t idx = xylem_next_live_slot(sm->occupied, sm->used, prev == NULL ? 0 : (int64_t)(*prev & 0xFFFFFFULL) + 1);
    if (idx < 0) {
        return false;
    }
    *out = ((uint64_t)sm->uid << 48) | ((uint64_t)(sm->gens[idx] & 0xFFFFFFU) << 24) | (uint64_t)idx;
    return true;
}

bool xylem_cslotmap_remove_slot(XyCompactSlotMap *sm, uint64_t packed_id, void *out_elem) {
    uint16_t id_uid = (uint16_t)(packed_id >> 48);
    uint32_t gen = (uint32_t)((packed_id >> 24) & 0xFFFFFFULL);
    uint32_t idx = (uint32_t)(packed_id & 0xFFFFFFULL);
    if (id_uid != sm->uid || (int64_t)idx >= sm->cap) {
        return false;
    }
    if (sm->occupied[idx] == 0 || sm->gens[idx] != gen) {
        return false;
    }
    memcpy(out_elem, sm->data + (size_t)idx * (size_t)sm->elem_size, (size_t)sm->elem_size);
    sm->occupied[idx] = 0;
    sm->len -= 1;
    /* Stage 5 deterministic slot retirement on 24-bit generation exhaustion (0xFFFFFF) */
    if (sm->gens[idx] < XY_CSLOTMAP_GEN_MAX) {
        sm->gens[idx] += 1;
        xylem_fifo_push_u32(&sm->free_queue, &sm->free_head, &sm->free_len, &sm->free_cap, idx, "compact slotmap freelist overflow");
    }
    return true;
}

XyCompactSlotMap *xylem_cslotmap_clone_shell(const XyCompactSlotMap *src) {
    XyCompactSlotMap *dst = (XyCompactSlotMap *)xylem_alloc((int64_t)sizeof(XyCompactSlotMap));
    dst->uid = src->uid;
    dst->elem_size = src->elem_size;
    dst->len = src->len;
    dst->used = src->used;
    dst->cap = src->cap;
    dst->free_head = src->free_head;
    dst->free_len = src->free_len;
    dst->free_cap = src->free_cap;
    if (src->cap > 0) {
        dst->gens = (uint32_t *)xylem_alloc(xylem_checked_mul_i64(src->cap, (int64_t)sizeof(uint32_t), "compact slotmap clone gens overflow"));
        dst->occupied = (uint8_t *)xylem_alloc(src->cap);
        dst->data = (uint8_t *)xylem_alloc(xylem_checked_mul_i64(src->cap, src->elem_size, "compact slotmap clone data overflow"));
        memcpy(dst->gens, src->gens, (size_t)src->cap * sizeof(uint32_t));
        memcpy(dst->occupied, src->occupied, (size_t)src->cap);
        memcpy(dst->data, src->data, (size_t)src->cap * (size_t)src->elem_size);
    }
    if (src->free_cap > 0) {
        dst->free_queue = (uint32_t *)xylem_alloc(xylem_checked_mul_i64(src->free_cap, (int64_t)sizeof(uint32_t), "compact slotmap clone freelist overflow"));
        memcpy(dst->free_queue, src->free_queue, (size_t)src->free_cap * sizeof(uint32_t));
    }
    return dst;
}

void xylem_cslotmap_free(XyCompactSlotMap *sm) {
    if (sm == NULL) {
        return;
    }
    xylem_free(sm->gens);
    xylem_free(sm->occupied);
    xylem_free(sm->data);
    xylem_free(sm->free_queue);
    xylem_free(sm);
}

/* ========================== Stage 5: Generational SecondaryMap (u64 uid, u32 gen/idx) ========================== */

typedef struct XySecondaryMap {
    uint64_t uid;
    int64_t elem_size;
    int64_t len;       /* live occupied count */
    int64_t cap;       /* allocated slot capacity */
    uint32_t *gens;    /* max observed 32-bit generation per slot */
    uint8_t *state;    /* bit 0 = seen, bit 1 = occupied */
    uint8_t *data;     /* contiguous elem storage */
} XySecondaryMap;

XySecondaryMap *xylem_secmap_new(uint64_t uid, int64_t elem_size) {
    if (elem_size <= 0) {
        elem_size = 1;
    }
    XySecondaryMap *sec = (XySecondaryMap *)xylem_alloc((int64_t)sizeof(XySecondaryMap));
    sec->uid = uid;
    sec->elem_size = elem_size;
    sec->len = 0;
    sec->cap = 0;
    sec->gens = NULL;
    sec->state = NULL;
    sec->data = NULL;
    return sec;
}

int64_t xylem_secmap_len(const XySecondaryMap *sec) {
    return sec->len;
}

int64_t xylem_secmap_cap(const XySecondaryMap *sec) {
    return sec->cap;
}

bool xylem_secmap_slot_occupied(const XySecondaryMap *sec, int64_t idx) {
    if (idx < 0 || idx >= sec->cap) {
        return false;
    }
    return (sec->state[idx] & 2) != 0;
}

void *xylem_secmap_slot_ptr_raw(const XySecondaryMap *sec, int64_t idx) {
    return (void *)(sec->data + (size_t)idx * (size_t)sec->elem_size);
}

void *xylem_secmap_prepare_set(XySecondaryMap *sec, uint64_t id_uid, uint32_t idx, uint32_t gen, bool *out_was_occupied) {
    if (id_uid != sec->uid) {
        xylem_trap("invalid handle");
    }
    int64_t idx64 = (int64_t)idx;
    if (idx64 >= sec->cap) {
        int64_t old_cap = sec->cap;
        int64_t new_cap = (old_cap == 0) ? 8 : old_cap;
        while (new_cap <= idx64) {
            if (new_cap > XY_SLOTMAP_MAX_CAP / 2) {
                new_cap = XY_SLOTMAP_MAX_CAP;
                break;
            }
            new_cap *= 2;
        }
        uint32_t *ngens = (uint32_t *)xylem_alloc(xylem_checked_mul_i64(new_cap, (int64_t)sizeof(uint32_t), "secmap gens overflow"));
        uint8_t *nstate = (uint8_t *)xylem_alloc(new_cap);
        uint8_t *ndata = (uint8_t *)xylem_alloc(xylem_checked_mul_i64(new_cap, sec->elem_size, "secmap data overflow"));
        if (old_cap > 0) {
            memcpy(ngens, sec->gens, (size_t)old_cap * sizeof(uint32_t));
            memcpy(nstate, sec->state, (size_t)old_cap);
            memcpy(ndata, sec->data, (size_t)old_cap * (size_t)sec->elem_size);
        }
        xylem_free(sec->gens);
        xylem_free(sec->state);
        xylem_free(sec->data);
        sec->gens = ngens;
        sec->state = nstate;
        sec->data = ndata;
        sec->cap = new_cap;
    }
    if ((sec->state[idx] & 1) != 0 && gen < sec->gens[idx]) {
        xylem_trap("invalid handle");
    }
    bool was_occ = ((sec->state[idx] & 2) != 0);
    *out_was_occupied = was_occ;
    if (!was_occ) {
        sec->len += 1;
    }
    sec->state[idx] = 3; /* seen + occupied */
    sec->gens[idx] = gen;
    return (void *)(sec->data + (size_t)idx * (size_t)sec->elem_size);
}

void *xylem_secmap_try_slot_ptr(const XySecondaryMap *sec, uint64_t id_uid, uint32_t idx, uint32_t gen) {
    if (id_uid != sec->uid || (int64_t)idx >= sec->cap) {
        return NULL;
    }
    if ((sec->state[idx] & 2) == 0 || sec->gens[idx] != gen) {
        return NULL;
    }
    return (void *)(sec->data + (size_t)idx * (size_t)sec->elem_size);
}

bool xylem_secmap_remove_slot(XySecondaryMap *sec, uint64_t id_uid, uint32_t idx, uint32_t gen, void *out_elem) {
    if (id_uid != sec->uid || (int64_t)idx >= sec->cap) {
        return false;
    }
    if ((sec->state[idx] & 2) == 0 || sec->gens[idx] != gen) {
        return false;
    }
    memcpy(out_elem, sec->data + (size_t)idx * (size_t)sec->elem_size, (size_t)sec->elem_size);
    sec->state[idx] = 1; /* seen, unoccupied */
    sec->len -= 1;
    return true;
}

void xylem_secmap_clear_meta(XySecondaryMap *sec) {
    if (sec->cap > 0 && sec->state != NULL) {
        for (int64_t i = 0; i < sec->cap; i++) {
            sec->state[i] &= (uint8_t)(~2U); /* preserve seen bit & gens[i] */
        }
    }
    sec->len = 0;
}

XySecondaryMap *xylem_secmap_clone_shell(const XySecondaryMap *src) {
    XySecondaryMap *dst = (XySecondaryMap *)xylem_alloc((int64_t)sizeof(XySecondaryMap));
    dst->uid = src->uid;
    dst->elem_size = src->elem_size;
    dst->len = src->len;
    dst->cap = src->cap;
    dst->gens = NULL;
    dst->state = NULL;
    dst->data = NULL;
    if (src->cap > 0) {
        dst->gens = (uint32_t *)xylem_alloc(xylem_checked_mul_i64(src->cap, (int64_t)sizeof(uint32_t), "secmap clone gens overflow"));
        dst->state = (uint8_t *)xylem_alloc(src->cap);
        dst->data = (uint8_t *)xylem_alloc(xylem_checked_mul_i64(src->cap, src->elem_size, "secmap clone data overflow"));
        memcpy(dst->gens, src->gens, (size_t)src->cap * sizeof(uint32_t));
        memcpy(dst->state, src->state, (size_t)src->cap);
        memcpy(dst->data, src->data, (size_t)src->cap * (size_t)src->elem_size);
    }
    return dst;
}

void xylem_secmap_free(XySecondaryMap *sec) {
    if (sec == NULL) {
        return;
    }
    xylem_free(sec->gens);
    xylem_free(sec->state);
    xylem_free(sec->data);
    xylem_free(sec);
}

/* ========================== Stage 5: GcArena Cheney BFS Scratch (8B Packed 32/32 Handles) ========================== */

typedef struct XyGcBfs {
    uint32_t old_uid;
    uint32_t new_uid;
    int64_t old_len;
    int64_t live_count;
    int64_t q_head;
    int64_t *fwd;   /* old_idx -> new_idx (-1 if unreachable) */
    int64_t *order; /* new_idx -> old_idx (also acts as BFS queue!) */
} XyGcBfs;

XyGcBfs *xylem_gc_bfs_new(uint32_t old_uid, uint32_t new_uid, int64_t old_len) {
    XyGcBfs *b = (XyGcBfs *)xylem_alloc((int64_t)sizeof(XyGcBfs));
    b->old_uid = old_uid;
    b->new_uid = new_uid;
    b->old_len = old_len;
    b->live_count = 0;
    b->q_head = 0;
    if (old_len > 0) {
        int64_t bytes = xylem_checked_mul_i64(old_len, (int64_t)sizeof(int64_t), "gc bfs table overflow");
        b->fwd = (int64_t *)xylem_alloc(bytes);
        b->order = (int64_t *)xylem_alloc(bytes);
        for (int64_t i = 0; i < old_len; i++) {
            b->fwd[i] = -1;
        }
    } else {
        b->fwd = NULL;
        b->order = NULL;
    }
    return b;
}

void xylem_gc_bfs_mark(XyGcBfs *b, uint64_t packed_id) {
    uint32_t id_uid = (uint32_t)(packed_id >> 32);
    uint32_t idx = (uint32_t)(packed_id & 0xFFFFFFFFULL);
    if (id_uid != b->old_uid || (int64_t)idx >= b->old_len) {
        xylem_trap("invalid handle");
    }
    if (b->fwd[idx] < 0) {
        int64_t nidx = b->live_count;
        b->fwd[idx] = nidx;
        b->order[nidx] = (int64_t)idx;
        b->live_count += 1;
    }
}

int64_t xylem_gc_bfs_pop(XyGcBfs *b) {
    if (b->q_head >= b->live_count) {
        return -1;
    }
    return b->order[b->q_head++];
}

int64_t xylem_gc_bfs_live_count(const XyGcBfs *b) {
    return b->live_count;
}

int64_t xylem_gc_bfs_order_at(const XyGcBfs *b, int64_t new_idx) {
    return b->order[new_idx];
}

int64_t xylem_gc_bfs_fwd_at(const XyGcBfs *b, int64_t old_idx) {
    if (old_idx < 0 || old_idx >= b->old_len) {
        return -1;
    }
    return b->fwd[old_idx];
}

uint64_t xylem_gc_bfs_remap(const XyGcBfs *b, uint64_t packed_id) {
    uint32_t id_uid = (uint32_t)(packed_id >> 32);
    uint32_t idx = (uint32_t)(packed_id & 0xFFFFFFFFULL);
    if (id_uid != b->old_uid || (int64_t)idx >= b->old_len || b->fwd[idx] < 0) {
        xylem_trap("invalid handle");
    }
    return ((uint64_t)b->new_uid << 32) | (uint64_t)(uint32_t)b->fwd[idx];
}

void xylem_gc_bfs_free(XyGcBfs *b) {
    if (b == NULL) {
        return;
    }
    xylem_free(b->fwd);
    xylem_free(b->order);
    xylem_free(b);
}

/* ========================== Stage 3: Scoped Fork-Join (`Par`) Persistent Worker Pool ========================== */

#define XY_PAR_MAX_WORKERS 7 /* Up to 8 total lanes (caller thread + 7 persistent background workers) */

typedef struct XyParWorkerJob {
    int kind; /* 0 = idle, 1 = par_for chunk, 2 = par_join branch */
    void (*for_fn)(void *, int64_t, int64_t);
    void (*join_fn)(void *);
    void *ctx;
    int64_t start;
    int64_t end;
} XyParWorkerJob;

typedef struct XyParWorker {
    pthread_t thread;
    pthread_cond_t wake_cv;
    uint64_t target_epoch;
    XyParWorkerJob job;
    bool started;
} XyParWorker;

typedef struct XyParPool {
    pthread_mutex_t mu;
    pthread_cond_t done_cv;
    XyParWorker workers[XY_PAR_MAX_WORKERS];
    int num_workers;
    int active_workers;
    bool shutdown;
    _Atomic int busy;
} XyParPool;

static XyParPool g_par_pool;
static pthread_once_t g_par_pool_once = PTHREAD_ONCE_INIT;
static _Thread_local bool g_in_par_pool = false;

static void *xylem_par_worker_main(void *raw) {
    int wid = (int)(intptr_t)raw;
    XyParWorker *w = &g_par_pool.workers[wid];
    g_in_par_pool = true;
    uint64_t seen_epoch = 0;
    for (;;) {
        pthread_mutex_lock(&g_par_pool.mu);
        while (!g_par_pool.shutdown && w->target_epoch == seen_epoch) {
            pthread_cond_wait(&w->wake_cv, &g_par_pool.mu);
        }
        if (g_par_pool.shutdown) {
            pthread_mutex_unlock(&g_par_pool.mu);
            break;
        }
        seen_epoch = w->target_epoch;
        XyParWorkerJob job = w->job;
        pthread_mutex_unlock(&g_par_pool.mu);

        if (job.kind == 1) {
            job.for_fn(job.ctx, job.start, job.end);
        } else if (job.kind == 2) {
            job.join_fn(job.ctx);
        }

        pthread_mutex_lock(&g_par_pool.mu);
        g_par_pool.active_workers -= 1;
        if (g_par_pool.active_workers == 0) {
            pthread_cond_signal(&g_par_pool.done_cv);
        }
        pthread_mutex_unlock(&g_par_pool.mu);
    }
    g_in_par_pool = false;
    return NULL;
}

static void xylem_par_pool_shutdown(void) {
    pthread_mutex_lock(&g_par_pool.mu);
    g_par_pool.shutdown = true;
    for (int i = 0; i < g_par_pool.num_workers; i++) {
        pthread_cond_signal(&g_par_pool.workers[i].wake_cv);
    }
    pthread_mutex_unlock(&g_par_pool.mu);
    for (int i = 0; i < g_par_pool.num_workers; i++) {
        if (g_par_pool.workers[i].started) {
            pthread_join(g_par_pool.workers[i].thread, NULL);
            g_par_pool.workers[i].started = false;
        }
        pthread_cond_destroy(&g_par_pool.workers[i].wake_cv);
    }
    pthread_cond_destroy(&g_par_pool.done_cv);
    pthread_mutex_destroy(&g_par_pool.mu);
}

static void xylem_par_pool_init(void) {
    memset(&g_par_pool, 0, sizeof(g_par_pool));
    pthread_mutex_init(&g_par_pool.mu, NULL);
    pthread_cond_init(&g_par_pool.done_cv, NULL);
    atomic_store_explicit(&g_par_pool.busy, 0, memory_order_relaxed);

    long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
    int total_lanes = (ncpu > 1) ? (int)ncpu : 1;
    if (total_lanes > XY_PAR_MAX_WORKERS + 1) {
        total_lanes = XY_PAR_MAX_WORKERS + 1;
    }
    int want_workers = total_lanes - 1;
    int created = 0;
    for (int i = 0; i < want_workers; i++) {
        XyParWorker *w = &g_par_pool.workers[i];
        pthread_cond_init(&w->wake_cv, NULL);
        w->target_epoch = 0;
        w->started = false;
        if (pthread_create(&w->thread, NULL, xylem_par_worker_main, (void *)(intptr_t)i) == 0) {
            w->started = true;
            created += 1;
        } else {
            pthread_cond_destroy(&w->wake_cv);
            break;
        }
    }
    g_par_pool.num_workers = created;
    atexit(xylem_par_pool_shutdown);
}

void xylem_par_join_run(void (*fn1)(void *), void *ctx1, void (*fn2)(void *), void *ctx2) {
    if (g_in_par_pool || g_tls_trap_frame != NULL) {
        /* Nested Par inside a worker/active pool call: run deterministically inline (deadlock-free). */
        fn1(ctx1);
        fn2(ctx2);
        return;
    }
    pthread_once(&g_par_pool_once, xylem_par_pool_init);
    if (g_par_pool.num_workers <= 0 ||
        atomic_exchange_explicit(&g_par_pool.busy, 1, memory_order_acq_rel) != 0) {
        fn1(ctx1);
        fn2(ctx2);
        return;
    }

    g_in_par_pool = true;
    pthread_mutex_lock(&g_par_pool.mu);
    if (g_par_pool.shutdown) {
        pthread_mutex_unlock(&g_par_pool.mu);
        g_in_par_pool = false;
        atomic_store_explicit(&g_par_pool.busy, 0, memory_order_release);
        fn1(ctx1);
        fn2(ctx2);
        return;
    }
    XyParWorker *w = &g_par_pool.workers[0];
    w->job.kind = 2;
    w->job.for_fn = NULL;
    w->job.join_fn = fn2;
    w->job.ctx = ctx2;
    w->job.start = 0;
    w->job.end = 0;
    g_par_pool.active_workers = 1;
    w->target_epoch += 1;
    pthread_cond_signal(&w->wake_cv);
    pthread_mutex_unlock(&g_par_pool.mu);

    fn1(ctx1);

    pthread_mutex_lock(&g_par_pool.mu);
    while (g_par_pool.active_workers > 0) {
        pthread_cond_wait(&g_par_pool.done_cv, &g_par_pool.mu);
    }
    pthread_mutex_unlock(&g_par_pool.mu);
    g_in_par_pool = false;
    atomic_store_explicit(&g_par_pool.busy, 0, memory_order_release);
}

void xylem_par_for(int64_t count, void (*fn)(void *, int64_t, int64_t), void *ctx) {
    if (count <= 0) {
        return;
    }
    if (count == 1 || g_in_par_pool || g_tls_trap_frame != NULL) {
        fn(ctx, 0, count);
        return;
    }
    pthread_once(&g_par_pool_once, xylem_par_pool_init);
    int max_lanes = g_par_pool.num_workers + 1;
    if (max_lanes <= 1 ||
        atomic_exchange_explicit(&g_par_pool.busy, 1, memory_order_acq_rel) != 0) {
        fn(ctx, 0, count);
        return;
    }

    int64_t lanes = (count < (int64_t)max_lanes) ? count : (int64_t)max_lanes;
    int64_t chunk = (count + lanes - 1) / lanes;
    int64_t e0 = (chunk < count) ? chunk : count;

    g_in_par_pool = true;
    pthread_mutex_lock(&g_par_pool.mu);
    if (g_par_pool.shutdown) {
        pthread_mutex_unlock(&g_par_pool.mu);
        g_in_par_pool = false;
        atomic_store_explicit(&g_par_pool.busy, 0, memory_order_release);
        fn(ctx, 0, count);
        return;
    }
    int dispatched = 0;
    for (int64_t l = 1; l < lanes; l++) {
        int64_t s = l * chunk;
        if (s >= count) {
            break;
        }
        int64_t e = s + chunk;
        if (e > count) {
            e = count;
        }
        XyParWorker *w = &g_par_pool.workers[dispatched];
        w->job.kind = 1;
        w->job.for_fn = fn;
        w->job.join_fn = NULL;
        w->job.ctx = ctx;
        w->job.start = s;
        w->job.end = e;
        w->target_epoch += 1;
        dispatched += 1;
    }
    g_par_pool.active_workers = dispatched;
    for (int i = 0; i < dispatched; i++) {
        pthread_cond_signal(&g_par_pool.workers[i].wake_cv);
    }
    pthread_mutex_unlock(&g_par_pool.mu);

    fn(ctx, 0, e0);

    if (dispatched > 0) {
        pthread_mutex_lock(&g_par_pool.mu);
        while (g_par_pool.active_workers > 0) {
            pthread_cond_wait(&g_par_pool.done_cv, &g_par_pool.mu);
        }
        pthread_mutex_unlock(&g_par_pool.mu);
    }
    g_in_par_pool = false;
    atomic_store_explicit(&g_par_pool.busy, 0, memory_order_release);
}

/* ========================== Stage 3: Layer 3 Structured Concurrency (`Task.scope`) ========================== */

typedef struct XyScope {
    pthread_t *threads;
    int64_t count;
    int64_t cap;
} XyScope;

typedef struct XySpawnArg {
    void (*fn)(void *);
    void *ctx;
} XySpawnArg;

static void *xylem_spawn_trampoline(void *raw) {
    XySpawnArg *a = (XySpawnArg *)raw;
    void (*fn)(void *) = a->fn;
    void *ctx = a->ctx;
    xylem_free(a);
    fn(ctx);
    return NULL;
}

XyScope *xylem_scope_new(void) {
    XyScope *sc = (XyScope *)xylem_alloc((int64_t)sizeof(XyScope));
    sc->threads = NULL;
    sc->count = 0;
    sc->cap = 0;
    atomic_fetch_add_explicit(&g_live_sync_objs, 1, memory_order_relaxed);
    return sc;
}

void xylem_scope_spawn(XyScope *sc, void (*fn)(void *), void *ctx) {
    if (sc->count >= sc->cap) {
        int64_t ncap = (sc->cap == 0) ? 4 : sc->cap * 2;
        pthread_t *nt = (pthread_t *)xylem_alloc(xylem_checked_mul_i64(ncap, (int64_t)sizeof(pthread_t), "scope thread list overflow"));
        if (sc->count > 0) {
            memcpy(nt, sc->threads, (size_t)sc->count * sizeof(pthread_t));
        }
        xylem_free(sc->threads);
        sc->threads = nt;
        sc->cap = ncap;
    }
    XySpawnArg *arg = (XySpawnArg *)xylem_alloc((int64_t)sizeof(XySpawnArg));
    arg->fn = fn;
    arg->ctx = ctx;
    if (pthread_create(&sc->threads[sc->count], NULL, xylem_spawn_trampoline, arg) != 0) {
        xylem_free(arg);
        xylem_trap("failed to spawn OS thread");
    }
    sc->count += 1;
}

void xylem_scope_join_and_free(XyScope *sc) {
    if (sc == NULL) {
        return;
    }
    for (int64_t i = 0; i < sc->count; i++) {
        pthread_join(sc->threads[i], NULL);
    }
    xylem_free(sc->threads);
    xylem_free(sc);
    atomic_fetch_sub_explicit(&g_live_sync_objs, 1, memory_order_acq_rel);
}

/* ========================== Stage 3: Layer 3 Split Linear Channel ========================== */

static int64_t xy_monotonic_ns_raw(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static void xy_cond_init_monotonic(pthread_cond_t *cv) {
#if !defined(__APPLE__)
    pthread_condattr_t attr;
    if (pthread_condattr_init(&attr) == 0) {
        (void)pthread_condattr_setclock(&attr, CLOCK_MONOTONIC);
        int rc = pthread_cond_init(cv, &attr);
        pthread_condattr_destroy(&attr);
        if (rc == 0) {
            return;
        }
    }
#endif
    pthread_cond_init(cv, NULL);
}

static int64_t xy_deadline_ns_from_ms(int64_t timeout_ms) {
    if (timeout_ms <= 0) {
        return 0;
    }
    /* Clamp to ~100 years in ms to prevent ns multiplication/addition overflow. */
    const int64_t max_ms = 3153600000000LL;
    int64_t clamped = (timeout_ms > max_ms) ? max_ms : timeout_ms;
    int64_t now = xy_monotonic_ns_raw();
    int64_t delta = clamped * 1000000LL;
    if (now > INT64_MAX - delta) {
        return INT64_MAX;
    }
    return now + delta;
}

/* Waits on `cv` (with `mu` held) until signaled or `deadline_ns` passes.
 * Returns true if timed out, false if woken before deadline. */
static bool xy_cond_timedwait_until(pthread_cond_t *cv, pthread_mutex_t *mu, int64_t deadline_ns) {
    int64_t now = xy_monotonic_ns_raw();
    int64_t rem = deadline_ns - now;
    if (rem <= 0) {
        return true;
    }
#if defined(__APPLE__)
    struct timespec rel;
    rel.tv_sec = (time_t)(rem / 1000000000LL);
    rel.tv_nsec = (long)(rem % 1000000000LL);
    int rc = pthread_cond_timedwait_relative_np(cv, mu, &rel);
#else
    struct timespec abs_ts;
    abs_ts.tv_sec = (time_t)(deadline_ns / 1000000000LL);
    abs_ts.tv_nsec = (long)(deadline_ns % 1000000000LL);
    int rc = pthread_cond_timedwait(cv, mu, &abs_ts);
#endif
    return (rc == ETIMEDOUT) || (xy_monotonic_ns_raw() >= deadline_ns);
}

typedef struct XySelectWaiter {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    bool woken;
} XySelectWaiter;

typedef struct XyChanNode {
    struct XyChanNode *next;
    uint8_t data[];
} XyChanNode;

typedef struct XyChannel {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int64_t elem_size;
    void (*drop_elem)(void *);
    int64_t sender_count;
    bool receiver_open;
    XySelectWaiter *select_waiter;
    XyChanNode *head;
    XyChanNode *tail;
} XyChannel;

/* Must be called with `ch->mu` held. Strict lock order: `ch->mu` -> `waiter->mu`. */
static void xy_chan_notify_select_locked(XyChannel *ch) {
    XySelectWaiter *w = ch->select_waiter;
    if (w != NULL) {
        pthread_mutex_lock(&w->mu);
        w->woken = true;
        pthread_cond_signal(&w->cv);
        pthread_mutex_unlock(&w->mu);
    }
}

static void xylem_chan_destroy(XyChannel *ch) {
    XyChanNode *cur = ch->head;
    while (cur != NULL) {
        XyChanNode *nxt = cur->next;
        if (ch->drop_elem != NULL) {
            ch->drop_elem((void *)cur->data);
        }
        xylem_free(cur);
        cur = nxt;
    }
    pthread_cond_destroy(&ch->cv);
    pthread_mutex_destroy(&ch->mu);
    xylem_free(ch);
    atomic_fetch_sub_explicit(&g_live_sync_objs, 1, memory_order_acq_rel);
}

XyChannel *xylem_chan_new(int64_t elem_size, void (*drop_elem)(void *)) {
    if (elem_size <= 0) {
        elem_size = 1;
    }
    XyChannel *ch = (XyChannel *)xylem_alloc((int64_t)sizeof(XyChannel));
    pthread_mutex_init(&ch->mu, NULL);
    xy_cond_init_monotonic(&ch->cv);
    ch->elem_size = elem_size;
    ch->drop_elem = drop_elem;
    ch->sender_count = 1;
    ch->receiver_open = true;
    ch->select_waiter = NULL;
    ch->head = NULL;
    ch->tail = NULL;
    atomic_fetch_add_explicit(&g_live_sync_objs, 1, memory_order_relaxed);
    return ch;
}

XyChannel *xylem_chan_clone_sender(XyChannel *ch) {
    pthread_mutex_lock(&ch->mu);
    ch->sender_count += 1;
    pthread_mutex_unlock(&ch->mu);
    return ch;
}

bool xylem_chan_send(XyChannel *ch, void *elem_ptr) {
    pthread_mutex_lock(&ch->mu);
    if (!ch->receiver_open) {
        void (*drop_fn)(void *) = ch->drop_elem;
        pthread_mutex_unlock(&ch->mu);
        if (drop_fn != NULL) {
            drop_fn(elem_ptr);
        }
        return false;
    }
    int64_t nbytes = xylem_checked_add_i64((int64_t)sizeof(XyChanNode), ch->elem_size, "channel node overflow");
    XyChanNode *node = (XyChanNode *)xylem_alloc(nbytes);
    node->next = NULL;
    memcpy(node->data, elem_ptr, (size_t)ch->elem_size);
    if (ch->tail != NULL) {
        ch->tail->next = node;
    } else {
        ch->head = node;
    }
    ch->tail = node;
    pthread_cond_signal(&ch->cv);
    xy_chan_notify_select_locked(ch);
    pthread_mutex_unlock(&ch->mu);
    return true;
}

void xylem_chan_close_sender(XyChannel *ch) {
    pthread_mutex_lock(&ch->mu);
    ch->sender_count -= 1;
    bool destroy = (ch->sender_count == 0 && !ch->receiver_open);
    pthread_cond_broadcast(&ch->cv);
    if (ch->sender_count == 0) {
        xy_chan_notify_select_locked(ch);
    }
    pthread_mutex_unlock(&ch->mu);
    if (destroy) {
        xylem_chan_destroy(ch);
    }
}

bool xylem_chan_recv(XyChannel *ch, void *out_elem) {
    pthread_mutex_lock(&ch->mu);
    while (ch->head == NULL && ch->sender_count > 0) {
        pthread_cond_wait(&ch->cv, &ch->mu);
    }
    if (ch->head == NULL) {
        pthread_mutex_unlock(&ch->mu);
        return false;
    }
    XyChanNode *node = ch->head;
    ch->head = node->next;
    if (ch->head == NULL) {
        ch->tail = NULL;
    }
    memcpy(out_elem, node->data, (size_t)ch->elem_size);
    xylem_free(node);
    pthread_mutex_unlock(&ch->mu);
    return true;
}

/* Returns TryRecv tag: 0 = TryOk, 1 = TryEmpty, 2 = TryClosed. */
int32_t xylem_chan_try_recv(XyChannel *ch, void *out_elem) {
    pthread_mutex_lock(&ch->mu);
    if (ch->head != NULL) {
        XyChanNode *node = ch->head;
        ch->head = node->next;
        if (ch->head == NULL) {
            ch->tail = NULL;
        }
        memcpy(out_elem, node->data, (size_t)ch->elem_size);
        xylem_free(node);
        pthread_mutex_unlock(&ch->mu);
        return 0;
    }
    int32_t status = (ch->sender_count == 0) ? 2 : 1;
    pthread_mutex_unlock(&ch->mu);
    return status;
}

/* Returns RecvTimeout tag: 0 = RecvOk, 1 = RecvTimedOut, 2 = RecvClosed. */
int32_t xylem_chan_recv_timeout(XyChannel *ch, int64_t timeout_ms, void *out_elem) {
    int64_t deadline_ns = xy_deadline_ns_from_ms(timeout_ms);
    pthread_mutex_lock(&ch->mu);
    if (timeout_ms > 0) {
        while (ch->head == NULL && ch->sender_count > 0) {
            if (xy_cond_timedwait_until(&ch->cv, &ch->mu, deadline_ns)) {
                break;
            }
        }
    }
    if (ch->head != NULL) {
        XyChanNode *node = ch->head;
        ch->head = node->next;
        if (ch->head == NULL) {
            ch->tail = NULL;
        }
        memcpy(out_elem, node->data, (size_t)ch->elem_size);
        xylem_free(node);
        pthread_mutex_unlock(&ch->mu);
        return 0;
    }
    int32_t status = (ch->sender_count == 0) ? 2 : 1;
    pthread_mutex_unlock(&ch->mu);
    return status;
}

static _Atomic uint64_t g_select_turn = 0;

/* Poll both linear MPSC channels fairly.
 * Returns Select2 tag (0..4) if immediately resolvable, or -1 if both are open and empty. */
static int32_t xy_chan_select2_poll(XyChannel *chA, XyChannel *chB, void *out_a, void *out_b) {
    bool a_first = (atomic_fetch_add_explicit(&g_select_turn, 1, memory_order_relaxed) & 1ULL) == 0;
    int32_t stA = 1;
    int32_t stB = 1;
    if (a_first) {
        stA = xylem_chan_try_recv(chA, out_a);
        if (stA == 0) return 0; /* SelectFirst */
        stB = xylem_chan_try_recv(chB, out_b);
        if (stB == 0) return 1; /* SelectSecond */
    } else {
        stB = xylem_chan_try_recv(chB, out_b);
        if (stB == 0) return 1; /* SelectSecond */
        stA = xylem_chan_try_recv(chA, out_a);
        if (stA == 0) return 0; /* SelectFirst */
    }
    if (stA == 2 && stB == 2) return 4; /* SelectBothClosed */
    if (stA == 2) return 2;             /* SelectFirstClosed */
    if (stB == 2) return 3;             /* SelectSecondClosed */
    return -1;                          /* Both open and empty */
}

/* Returns Select2 tag:
 * 0 = SelectFirst, 1 = SelectSecond, 2 = SelectFirstClosed,
 * 3 = SelectSecondClosed, 4 = SelectBothClosed, 5 = SelectTimedOut. */
int32_t xylem_chan_select2(
    XyChannel *chA, XyChannel *chB, bool has_timeout, int64_t timeout_ms, void *out_a, void *out_b) {
    if (chA == chB) {
        xylem_trap("Channel.select2 on identical channel");
    }
    int32_t fast = xy_chan_select2_poll(chA, chB, out_a, out_b);
    if (fast >= 0) {
        return fast;
    }
    if (has_timeout && timeout_ms <= 0) {
        return 5; /* SelectTimedOut */
    }
    int64_t deadline_ns = has_timeout ? xy_deadline_ns_from_ms(timeout_ms) : 0;

    XySelectWaiter waiter;
    pthread_mutex_init(&waiter.mu, NULL);
    xy_cond_init_monotonic(&waiter.cv);
    waiter.woken = false;

    int32_t result = 5;
    for (;;) {
        pthread_mutex_lock(&waiter.mu);
        waiter.woken = false;
        pthread_mutex_unlock(&waiter.mu);

        bool need_sleep = true;
        bool regA = false;
        bool regB = false;

        pthread_mutex_lock(&chA->mu);
        if (chA->head != NULL || chA->sender_count == 0) {
            need_sleep = false;
        } else {
            chA->select_waiter = &waiter;
            regA = true;
        }
        pthread_mutex_unlock(&chA->mu);

        if (need_sleep) {
            pthread_mutex_lock(&chB->mu);
            if (chB->head != NULL || chB->sender_count == 0) {
                need_sleep = false;
            } else {
                chB->select_waiter = &waiter;
                regB = true;
            }
            pthread_mutex_unlock(&chB->mu);
        }

        bool timed_out = false;
        if (need_sleep) {
            pthread_mutex_lock(&waiter.mu);
            while (!waiter.woken) {
                if (has_timeout) {
                    if (xy_cond_timedwait_until(&waiter.cv, &waiter.mu, deadline_ns)) {
                        timed_out = true;
                        break;
                    }
                } else {
                    pthread_cond_wait(&waiter.cv, &waiter.mu);
                }
            }
            pthread_mutex_unlock(&waiter.mu);
        }

        /* Unregister under each channel's mutex BEFORE touching/destroying `waiter` on stack. */
        if (regA) {
            pthread_mutex_lock(&chA->mu);
            if (chA->select_waiter == &waiter) {
                chA->select_waiter = NULL;
            }
            pthread_mutex_unlock(&chA->mu);
        }
        if (regB) {
            pthread_mutex_lock(&chB->mu);
            if (chB->select_waiter == &waiter) {
                chB->select_waiter = NULL;
            }
            pthread_mutex_unlock(&chB->mu);
        }

        int32_t polled = xy_chan_select2_poll(chA, chB, out_a, out_b);
        if (polled >= 0) {
            result = polled;
            break;
        }
        if (timed_out) {
            result = 5; /* SelectTimedOut */
            break;
        }
    }

    pthread_cond_destroy(&waiter.cv);
    pthread_mutex_destroy(&waiter.mu);
    return result;
}

void xylem_chan_close_receiver(XyChannel *ch) {
    pthread_mutex_lock(&ch->mu);
    ch->receiver_open = false;
    void (*drop_fn)(void *) = ch->drop_elem;
    XyChanNode *drain = ch->head;
    ch->head = NULL;
    ch->tail = NULL;
    bool destroy = (ch->sender_count == 0);
    pthread_cond_broadcast(&ch->cv);
    pthread_mutex_unlock(&ch->mu);
    while (drain != NULL) {
        XyChanNode *nxt = drain->next;
        if (drop_fn != NULL) {
            drop_fn((void *)drain->data);
        }
        xylem_free(drain);
        drain = nxt;
    }
    if (destroy) {
        xylem_chan_destroy(ch);
    }
}

/* ========================== Stage 3: Layer 3 Linear Oneshot ========================== */

typedef struct XyOneshot {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int64_t elem_size;
    int32_t state;      /* 0 = empty, 1 = sent, 2 = aborted (ReqChannel shutdown) */
    int32_t endpoints;  /* starts at 2 (Reply + Awaiter) */
    uint8_t data[];
} XyOneshot;

static void xylem_oneshot_destroy(XyOneshot *os) {
    pthread_cond_destroy(&os->cv);
    pthread_mutex_destroy(&os->mu);
    xylem_free(os);
    atomic_fetch_sub_explicit(&g_live_sync_objs, 1, memory_order_acq_rel);
}

XyOneshot *xylem_oneshot_new(int64_t elem_size) {
    if (elem_size <= 0) {
        elem_size = 1;
    }
    int64_t nbytes = xylem_checked_add_i64((int64_t)sizeof(XyOneshot), elem_size, "oneshot size overflow");
    XyOneshot *os = (XyOneshot *)xylem_alloc(nbytes);
    pthread_mutex_init(&os->mu, NULL);
    pthread_cond_init(&os->cv, NULL);
    os->elem_size = elem_size;
    os->state = 0;
    os->endpoints = 2;
    atomic_fetch_add_explicit(&g_live_sync_objs, 1, memory_order_relaxed);
    return os;
}

void xylem_oneshot_send(XyOneshot *os, const void *elem_ptr) {
    pthread_mutex_lock(&os->mu);
    memcpy(os->data, elem_ptr, (size_t)os->elem_size);
    os->state = 1;
    os->endpoints -= 1;
    bool destroy = (os->endpoints == 0);
    pthread_cond_signal(&os->cv);
    pthread_mutex_unlock(&os->mu);
    if (destroy) {
        xylem_oneshot_destroy(os);
    }
}

static void xylem_oneshot_abort(XyOneshot *os) {
    pthread_mutex_lock(&os->mu);
    os->state = 2;
    os->endpoints -= 1;
    bool destroy = (os->endpoints == 0);
    pthread_cond_signal(&os->cv);
    pthread_mutex_unlock(&os->mu);
    if (destroy) {
        xylem_oneshot_destroy(os);
    }
}

void xylem_oneshot_recv(XyOneshot *os, void *out_elem) {
    pthread_mutex_lock(&os->mu);
    while (os->state == 0) {
        pthread_cond_wait(&os->cv, &os->mu);
    }
    if (os->state != 1) {
        pthread_mutex_unlock(&os->mu);
        xylem_trap("oneshot aborted unexpectedly");
    }
    memcpy(out_elem, os->data, (size_t)os->elem_size);
    os->endpoints -= 1;
    bool destroy = (os->endpoints == 0);
    pthread_mutex_unlock(&os->mu);
    if (destroy) {
        xylem_oneshot_destroy(os);
    }
}

static bool xylem_oneshot_recv_maybe(XyOneshot *os, void *out_elem) {
    pthread_mutex_lock(&os->mu);
    while (os->state == 0) {
        pthread_cond_wait(&os->cv, &os->mu);
    }
    bool ok = (os->state == 1);
    if (ok) {
        memcpy(out_elem, os->data, (size_t)os->elem_size);
    }
    os->endpoints -= 1;
    bool destroy = (os->endpoints == 0);
    pthread_mutex_unlock(&os->mu);
    if (destroy) {
        xylem_oneshot_destroy(os);
    }
    return ok;
}

/* ========================== Stage 3: Layer 3 Typed ReqChannel ========================== */

typedef struct XyReqNode {
    struct XyReqNode *next;
    XyOneshot *reply;
    uint8_t req_data[];
} XyReqNode;

typedef struct XyReqChannel {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int64_t req_size;
    int64_t resp_size;
    void (*drop_req)(void *);
    int64_t sender_count;
    bool receiver_open;
    XyReqNode *head;
    XyReqNode *tail;
} XyReqChannel;

static void xylem_reqchan_destroy(XyReqChannel *rc) {
    XyReqNode *cur = rc->head;
    while (cur != NULL) {
        XyReqNode *nxt = cur->next;
        if (rc->drop_req != NULL) {
            rc->drop_req((void *)cur->req_data);
        }
        xylem_oneshot_abort(cur->reply);
        xylem_free(cur);
        cur = nxt;
    }
    pthread_cond_destroy(&rc->cv);
    pthread_mutex_destroy(&rc->mu);
    xylem_free(rc);
    atomic_fetch_sub_explicit(&g_live_sync_objs, 1, memory_order_acq_rel);
}

XyReqChannel *xylem_reqchan_new(int64_t req_size, int64_t resp_size, void (*drop_req)(void *)) {
    if (req_size <= 0) {
        req_size = 1;
    }
    if (resp_size <= 0) {
        resp_size = 1;
    }
    XyReqChannel *rc = (XyReqChannel *)xylem_alloc((int64_t)sizeof(XyReqChannel));
    pthread_mutex_init(&rc->mu, NULL);
    xy_cond_init_monotonic(&rc->cv);
    rc->req_size = req_size;
    rc->resp_size = resp_size;
    rc->drop_req = drop_req;
    rc->sender_count = 1;
    rc->receiver_open = true;
    rc->head = NULL;
    rc->tail = NULL;
    atomic_fetch_add_explicit(&g_live_sync_objs, 1, memory_order_relaxed);
    return rc;
}

XyReqChannel *xylem_reqchan_clone_sender(XyReqChannel *rc) {
    pthread_mutex_lock(&rc->mu);
    rc->sender_count += 1;
    pthread_mutex_unlock(&rc->mu);
    return rc;
}

bool xylem_reqchan_call(XyReqChannel *rc, void *req_ptr, void *out_resp) {
    pthread_mutex_lock(&rc->mu);
    if (!rc->receiver_open) {
        void (*drop_fn)(void *) = rc->drop_req;
        pthread_mutex_unlock(&rc->mu);
        if (drop_fn != NULL) {
            drop_fn(req_ptr);
        }
        return false;
    }
    XyOneshot *os = xylem_oneshot_new(rc->resp_size);
    int64_t nbytes = xylem_checked_add_i64((int64_t)sizeof(XyReqNode), rc->req_size, "reqchan node overflow");
    XyReqNode *node = (XyReqNode *)xylem_alloc(nbytes);
    node->next = NULL;
    node->reply = os;
    memcpy(node->req_data, req_ptr, (size_t)rc->req_size);
    if (rc->tail != NULL) {
        rc->tail->next = node;
    } else {
        rc->head = node;
    }
    rc->tail = node;
    pthread_cond_signal(&rc->cv);
    pthread_mutex_unlock(&rc->mu);
    return xylem_oneshot_recv_maybe(os, out_resp);
}

void xylem_reqchan_close_sender(XyReqChannel *rc) {
    pthread_mutex_lock(&rc->mu);
    rc->sender_count -= 1;
    bool destroy = (rc->sender_count == 0 && !rc->receiver_open);
    pthread_cond_broadcast(&rc->cv);
    pthread_mutex_unlock(&rc->mu);
    if (destroy) {
        xylem_reqchan_destroy(rc);
    }
}

bool xylem_reqchan_accept(XyReqChannel *rc, void *out_req, void **out_reply) {
    pthread_mutex_lock(&rc->mu);
    while (rc->head == NULL && rc->sender_count > 0) {
        pthread_cond_wait(&rc->cv, &rc->mu);
    }
    if (rc->head == NULL) {
        pthread_mutex_unlock(&rc->mu);
        return false;
    }
    XyReqNode *node = rc->head;
    rc->head = node->next;
    if (rc->head == NULL) {
        rc->tail = NULL;
    }
    memcpy(out_req, node->req_data, (size_t)rc->req_size);
    *out_reply = (void *)node->reply;
    xylem_free(node);
    pthread_mutex_unlock(&rc->mu);
    return true;
}

/* Returns RecvTimeout tag: 0 = RecvOk, 1 = RecvTimedOut, 2 = RecvClosed. */
int32_t xylem_reqchan_accept_timeout(XyReqChannel *rc, int64_t timeout_ms, void *out_req, void **out_reply) {
    int64_t deadline_ns = xy_deadline_ns_from_ms(timeout_ms);
    pthread_mutex_lock(&rc->mu);
    if (timeout_ms > 0) {
        while (rc->head == NULL && rc->sender_count > 0) {
            if (xy_cond_timedwait_until(&rc->cv, &rc->mu, deadline_ns)) {
                break;
            }
        }
    }
    if (rc->head != NULL) {
        XyReqNode *node = rc->head;
        rc->head = node->next;
        if (rc->head == NULL) {
            rc->tail = NULL;
        }
        memcpy(out_req, node->req_data, (size_t)rc->req_size);
        *out_reply = (void *)node->reply;
        xylem_free(node);
        pthread_mutex_unlock(&rc->mu);
        return 0;
    }
    int32_t status = (rc->sender_count == 0) ? 2 : 1;
    pthread_mutex_unlock(&rc->mu);
    return status;
}

void xylem_reqchan_close_receiver(XyReqChannel *rc) {
    pthread_mutex_lock(&rc->mu);
    rc->receiver_open = false;
    void (*drop_fn)(void *) = rc->drop_req;
    XyReqNode *drain = rc->head;
    rc->head = NULL;
    rc->tail = NULL;
    bool destroy = (rc->sender_count == 0);
    pthread_cond_broadcast(&rc->cv);
    pthread_mutex_unlock(&rc->mu);
    while (drain != NULL) {
        XyReqNode *nxt = drain->next;
        if (drop_fn != NULL) {
            drop_fn((void *)drain->req_data);
        }
        xylem_oneshot_abort(drain->reply);
        xylem_free(drain);
        drain = nxt;
    }
    if (destroy) {
        xylem_reqchan_destroy(rc);
    }
}

/* ========================== Layer 3 Cooperative Cancellation (`CancelToken`) ========================== */

#define XY_IO_ERR_TIMED_OUT 1000001LL
#define XY_IO_ERR_CANCELLED 1000002LL

typedef struct XyCancel {
    _Atomic bool cancelled;
    _Atomic int64_t refcount; /* starts at 2: CancelTrigger + initial CancelToken */
    int pipe_rd;
    int pipe_wr;
} XyCancel;

static void xy_fd_set_nonblock_cloexec(int fd) {
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags >= 0) {
        (void)fcntl(fd, F_SETFL, flags | O_NONBLOCK);
    }
    (void)fcntl(fd, F_SETFD, FD_CLOEXEC);
}

static void xy_cancel_release(XyCancel *c) {
    int64_t prev = atomic_fetch_sub_explicit(&c->refcount, 1, memory_order_acq_rel);
    if (prev <= 0) {
        xylem_trap("double close of Cancel handle detected");
    }
    if (prev == 1) {
        close(c->pipe_rd);
        close(c->pipe_wr);
        xylem_free(c);
        atomic_fetch_sub_explicit(&g_live_sync_objs, 1, memory_order_acq_rel);
    }
}

uint64_t xylem_cancel_new(void) {
    int fds[2] = {-1, -1};
    if (pipe(fds) != 0) {
        xylem_trap("failed to create cancel pipe");
    }
    xy_fd_set_nonblock_cloexec(fds[0]);
    xy_fd_set_nonblock_cloexec(fds[1]);
    XyCancel *c = (XyCancel *)xylem_alloc((int64_t)sizeof(XyCancel));
    atomic_init(&c->cancelled, false);
    atomic_init(&c->refcount, 2);
    c->pipe_rd = fds[0];
    c->pipe_wr = fds[1];
    atomic_fetch_add_explicit(&g_live_sync_objs, 1, memory_order_relaxed);
    return (uint64_t)(uintptr_t)c;
}

uint64_t xylem_cancel_clone_token(uint64_t h) {
    XyCancel *c = (XyCancel *)(uintptr_t)h;
    atomic_fetch_add_explicit(&c->refcount, 1, memory_order_relaxed);
    return h;
}

void xylem_cancel_trigger(uint64_t h) {
    XyCancel *c = (XyCancel *)(uintptr_t)h;
    bool was = atomic_exchange_explicit(&c->cancelled, true, memory_order_acq_rel);
    if (!was) {
        uint8_t wake = 1;
        ssize_t wr = write(c->pipe_wr, &wake, 1);
        (void)wr;
    }
    xy_cancel_release(c);
}

void xylem_cancel_close_trigger(uint64_t h) {
    xy_cancel_release((XyCancel *)(uintptr_t)h);
}

bool xylem_cancel_is_cancelled(uint64_t h) {
    XyCancel *c = (XyCancel *)(uintptr_t)h;
    return atomic_load_explicit(&c->cancelled, memory_order_acquire);
}

void xylem_cancel_close_token(uint64_t h) {
    xy_cancel_release((XyCancel *)(uintptr_t)h);
}

/* ========================== Layer 3 Linear IO ========================== */

void xylem_console_print(const XyString *s) {
    xylem_print_str(s);
}

/* Shared raw-FD stdin line buffer (Console is linear so single-owner access).
 * Using raw read(STDIN_FILENO) avoids stdio FILE buffering mismatch with poll(). */
static uint8_t g_stdin_buf[4096];
static int64_t g_stdin_pos = 0;
static int64_t g_stdin_len = 0;

/* Read one line from stdin (stripping trailing \n and optional \r\n).
 * Supports optional cooperative cancellation (`cancel != NULL`) and monotonic timeout
 * (`has_timeout && timeout_ms >= 0`).
 * On Ok: returns non-NULL XyString* and sets *out_err = 0.
 * On clean EOF (0 bytes before EOF): returns NULL and sets *out_err = 0.
 * On TimedOut: returns NULL and sets *out_err = XY_IO_ERR_TIMED_OUT.
 * On Cancelled: returns NULL and sets *out_err = XY_IO_ERR_CANCELLED.
 * On OS I/O error: returns NULL and sets *out_err > 0 (POSIX errno).
 * On invalid UTF-8 at byte offset `bad`: returns NULL and sets *out_err = -(bad + 1) (< 0). */
static XyString *xy_stdin_read_line(
    XyCancel *cancel, bool has_timeout, int64_t timeout_ms, int64_t *out_err) {
    if (cancel != NULL && atomic_load_explicit(&cancel->cancelled, memory_order_acquire)) {
        *out_err = XY_IO_ERR_CANCELLED;
        return NULL;
    }
    int64_t deadline_ns = (has_timeout && timeout_ms > 0) ? xy_deadline_ns_from_ms(timeout_ms) : 0;
    int64_t cap = 128;
    int64_t len = 0;
    uint8_t *buf = (uint8_t *)xylem_alloc(cap);
    bool got_any = false;
    for (;;) {
        if (g_stdin_pos < g_stdin_len) {
            uint8_t ch = g_stdin_buf[g_stdin_pos++];
            got_any = true;
            if (ch == '\n') {
                break;
            }
            if (len == cap) {
                if (cap > INT64_MAX / 2) {
                    xylem_free(buf);
                    xylem_trap("console readLine buffer overflow");
                }
                int64_t new_cap = cap * 2;
                uint8_t *nb = (uint8_t *)xylem_alloc(new_cap);
                memcpy(nb, buf, (size_t)len);
                xylem_free(buf);
                buf = nb;
                cap = new_cap;
            }
            buf[len++] = ch;
            continue;
        }
        if (cancel != NULL || has_timeout) {
            if (cancel != NULL && atomic_load_explicit(&cancel->cancelled, memory_order_acquire)) {
                xylem_free(buf);
                *out_err = XY_IO_ERR_CANCELLED;
                return NULL;
            }
            int poll_ms = -1;
            if (has_timeout) {
                if (timeout_ms <= 0) {
                    poll_ms = 0;
                } else {
                    int64_t rem_ns = deadline_ns - xy_monotonic_ns_raw();
                    if (rem_ns <= 0) {
                        xylem_free(buf);
                        *out_err = XY_IO_ERR_TIMED_OUT;
                        return NULL;
                    }
                    int64_t rem_ms = (rem_ns + 999999LL) / 1000000LL;
                    poll_ms = (rem_ms > (int64_t)INT32_MAX) ? INT32_MAX : (int)rem_ms;
                }
            }
            struct pollfd pfds[2];
            pfds[0].fd = STDIN_FILENO;
            pfds[0].events = POLLIN;
            pfds[0].revents = 0;
            nfds_t nfds = 1;
            if (cancel != NULL) {
                pfds[1].fd = cancel->pipe_rd;
                pfds[1].events = POLLIN;
                pfds[1].revents = 0;
                nfds = 2;
            }
            int pr = poll(pfds, nfds, poll_ms);
            if (pr < 0) {
                if (errno == EINTR) {
                    continue;
                }
                int saved_errno = errno;
                xylem_free(buf);
                *out_err = (saved_errno > 0) ? (int64_t)saved_errno : 1;
                return NULL;
            }
            if (cancel != NULL &&
                ((pfds[1].revents & (POLLIN | POLLHUP | POLLERR)) ||
                 atomic_load_explicit(&cancel->cancelled, memory_order_acquire))) {
                xylem_free(buf);
                *out_err = XY_IO_ERR_CANCELLED;
                return NULL;
            }
            if (pr == 0) {
                if (has_timeout && (timeout_ms <= 0 || xy_monotonic_ns_raw() >= deadline_ns)) {
                    xylem_free(buf);
                    *out_err = XY_IO_ERR_TIMED_OUT;
                    return NULL;
                }
                continue;
            }
            if (!(pfds[0].revents & (POLLIN | POLLHUP | POLLERR | POLLNVAL))) {
                continue;
            }
        }
        errno = 0;
        ssize_t nr = read(STDIN_FILENO, g_stdin_buf, sizeof(g_stdin_buf));
        if (nr < 0) {
            if (errno == EINTR) {
                continue;
            }
            int saved_errno = errno;
            xylem_free(buf);
            *out_err = (saved_errno > 0) ? (int64_t)saved_errno : 1;
            return NULL;
        }
        if (nr == 0) {
            if (!got_any) {
                xylem_free(buf);
                *out_err = 0;
                return NULL;
            }
            break;
        }
        g_stdin_pos = 0;
        g_stdin_len = (int64_t)nr;
    }
    if (len > 0 && buf[len - 1] == '\r') {
        len--;
    }
    int64_t bad = xylem_utf8_validate(buf, len);
    if (bad >= 0) {
        xylem_free(buf);
        *out_err = (bad == INT64_MAX) ? INT64_MIN : -(bad + 1);
        return NULL;
    }
    XyString *s = xylem_str_from_lit(buf, len);
    xylem_free(buf);
    *out_err = 0;
    return s;
}

XyString *xylem_console_read_line(int64_t *out_err) {
    return xy_stdin_read_line(NULL, false, 0, out_err);
}

XyString *xylem_console_read_line_cancel(uint64_t cancel_h, int64_t timeout_ms, int64_t *out_err) {
    XyCancel *c = (XyCancel *)(uintptr_t)cancel_h;
    return xy_stdin_read_line(c, timeout_ms >= 0, timeout_ms, out_err);
}

void *xylem_file_open_write(const XyString *path, int64_t *out_err) {
    if (path->len > 0 && memchr(path->data, '\0', (size_t)path->len) != NULL) {
        *out_err = (int64_t)EINVAL;
        return NULL;
    }
    errno = 0;
    FILE *fp = fopen((const char *)path->data, "wb");
    if (fp == NULL) {
        *out_err = (errno > 0) ? (int64_t)errno : 1;
        return NULL;
    }
    atomic_fetch_add_explicit(&g_live_files, 1, memory_order_relaxed);
    *out_err = 0;
    return (void *)fp;
}

void *xylem_file_open_read(const XyString *path, int64_t *out_err) {
    if (path->len > 0 && memchr(path->data, '\0', (size_t)path->len) != NULL) {
        *out_err = (int64_t)EINVAL;
        return NULL;
    }
    errno = 0;
    FILE *fp = fopen((const char *)path->data, "rb");
    if (fp == NULL) {
        *out_err = (errno > 0) ? (int64_t)errno : 1;
        return NULL;
    }
    atomic_fetch_add_explicit(&g_live_files, 1, memory_order_relaxed);
    *out_err = 0;
    return (void *)fp;
}

int64_t xylem_file_write(void *fp_raw, const XyString *data) {
    FILE *fp = (FILE *)fp_raw;
    if (data->len > 0) {
        errno = 0;
        size_t written = fwrite(data->data, 1, (size_t)data->len, fp);
        if (written != (size_t)data->len) {
            return (errno > 0) ? (int64_t)errno : 1;
        }
    }
    errno = 0;
    if (fflush(fp) != 0) {
        return (errno > 0) ? (int64_t)errno : 1;
    }
    return 0;
}

/* On Ok: returns non-NULL XyString* and sets *out_err = 0.
 * On OS I/O error: returns NULL and sets *out_err > 0 (POSIX errno).
 * On invalid UTF-8 at byte offset `bad`: returns NULL and sets *out_err = -(bad + 1) (< 0, disjoint from errno). */
XyString *xylem_file_read_all(void *fp_raw, int64_t *out_err) {
    FILE *fp = (FILE *)fp_raw;
    int64_t cap = 256;
    int64_t len = 0;
    uint8_t *buf = (uint8_t *)xylem_alloc(cap);
    for (;;) {
        if (len == cap) {
            if (cap > INT64_MAX / 2) {
                xylem_free(buf);
                xylem_trap("file read buffer overflow");
            }
            int64_t new_cap = cap * 2;
            uint8_t *nb = (uint8_t *)xylem_alloc(new_cap);
            memcpy(nb, buf, (size_t)len);
            xylem_free(buf);
            buf = nb;
            cap = new_cap;
        }
        errno = 0;
        size_t n = fread(buf + len, 1, (size_t)(cap - len), fp);
        len += (int64_t)n;
        if (n == 0) {
            if (ferror(fp)) {
                int saved_errno = errno;
                xylem_free(buf);
                *out_err = (saved_errno > 0) ? (int64_t)saved_errno : 1;
                return NULL;
            }
            break;
        }
    }
    int64_t bad = xylem_utf8_validate(buf, len);
    if (bad >= 0) {
        xylem_free(buf);
        *out_err = (bad == INT64_MAX) ? INT64_MIN : -(bad + 1);
        return NULL;
    }
    XyString *s = xylem_str_from_lit(buf, len);
    xylem_free(buf);
    *out_err = 0;
    return s;
}

/* Classify an internal Xylem I/O error code into the `IoError` ADT representation:
 *   code == 0 -> tag 0 (Eof), payload 0
 *   code < 0  -> tag 1 (InvalidUtf8 Int), payload = -(code + 1)
 *   code == ENOENT -> tag 2 (NotFound), payload 0
 *   code == EACCES || code == EPERM -> tag 3 (PermissionDenied), payload 0
 *   code == XY_IO_ERR_TIMED_OUT || code == ETIMEDOUT -> tag 5 (TimedOut), payload 0
 *   code == XY_IO_ERR_CANCELLED || code == ECANCELED -> tag 6 (Cancelled), payload 0
 *   other code > 0 -> tag 4 (OsError Int), payload = code */
int64_t xylem_io_error_classify(int64_t code, int64_t *out_payload) {
    if (code == 0) {
        *out_payload = 0;
        return 0;
    }
    if (code < 0) {
        *out_payload = (code == INT64_MIN) ? INT64_MAX : -(code + 1);
        return 1;
    }
    if (code == (int64_t)ENOENT) {
        *out_payload = 0;
        return 2;
    }
    if (code == (int64_t)EACCES || code == (int64_t)EPERM) {
        *out_payload = 0;
        return 3;
    }
    if (code == XY_IO_ERR_TIMED_OUT || code == (int64_t)ETIMEDOUT) {
        *out_payload = 0;
        return 5;
    }
    if (code == XY_IO_ERR_CANCELLED || code == (int64_t)ECANCELED) {
        *out_payload = 0;
        return 6;
    }
    *out_payload = code;
    return 4;
}

int64_t xylem_file_close(void *fp_raw) {
    FILE *fp = (FILE *)fp_raw;
    int64_t prev = atomic_fetch_sub_explicit(&g_live_files, 1, memory_order_acq_rel);
    if (prev <= 0) {
        xylem_trap("double close of File detected");
    }
    errno = 0;
    if (fclose(fp) != 0) {
        int saved_errno = errno;
        return (saved_errno > 0) ? (int64_t)saved_errno : 1;
    }
    return 0;
}

/* ============================================================================
 * Stage 7: Deterministic Hashing (`Hash.hash`) & Diagnostic Formatting (`Debug`)
 * ============================================================================ */

uint64_t xylem_hash_bytes(const uint8_t *ptr, int64_t len) {
    uint64_t h = 14695981039346656037ULL;
    for (int64_t i = 0; i < len; i++) {
        h ^= (uint64_t)ptr[i];
        h *= 1099511628211ULL;
    }
    return h;
}

uint64_t xylem_hash_str(const XyString *s) {
    return xylem_hash_bytes(s->data, s->len);
}

XyString *xylem_debug_const(int64_t kind) {
    const char *lit = "<opaque>";
    switch (kind) {
        case 0: lit = "True"; break;
        case 1: lit = "False"; break;
        case 2: lit = "()"; break;
        case 3: lit = "<fn>"; break;
        case 4: lit = "<Console>"; break;
        case 5: lit = "<File>"; break;
        case 6: lit = "<Arena>"; break;
        case 7: lit = "<SlotMap>"; break;
        case 8: lit = "<CompactSlotMap>"; break;
        case 9: lit = "<SecondaryMap>"; break;
        case 10: lit = "<GcArena>"; break;
        case 11: lit = "<Scope>"; break;
        case 12: lit = "<Channel>"; break;
        default: lit = "<opaque>"; break;
    }
    return xylem_str_from_lit((const uint8_t *)lit, (int64_t)strlen(lit));
}

XyString *xylem_debug_uint64(uint64_t v) {
    return xylem_str_format("%" PRIu64, v);
}

/* Shortest round-trip IEEE 754 binary64 decimal formatter (Dragon4 / Burger-Dybvig).
 * Matches `Xylem.Core.formatFiniteFloat` in `Xylem/Core/Eval.lean` bit-for-bit on every
 * finite IEEE 754 double, with zero heap allocation and zero libc locale/printf quirks. */
#define XY_BI_CAP 48

typedef struct {
    uint32_t limbs[XY_BI_CAP];
    int len;
} XyBigInt;

static void xy_bi_set_u64(XyBigInt *b, uint64_t v) {
    if (v == 0) {
        b->len = 0;
    } else if (v <= 0xFFFFFFFFULL) {
        b->limbs[0] = (uint32_t)v;
        b->len = 1;
    } else {
        b->limbs[0] = (uint32_t)(v & 0xFFFFFFFFULL);
        b->limbs[1] = (uint32_t)(v >> 32);
        b->len = 2;
    }
}

static void xy_bi_mul_u32(XyBigInt *b, uint32_t m) {
    if (b->len == 0 || m == 1) return;
    if (m == 0) { b->len = 0; return; }
    uint64_t carry = 0;
    for (int i = 0; i < b->len; i++) {
        uint64_t prod = (uint64_t)b->limbs[i] * (uint64_t)m + carry;
        b->limbs[i] = (uint32_t)(prod & 0xFFFFFFFFULL);
        carry = prod >> 32;
    }
    if (carry != 0) {
        if (b->len >= XY_BI_CAP) {
            xylem_trap("float format overflow");
        }
        b->limbs[b->len++] = (uint32_t)carry;
    }
}

static void xy_bi_mul_pow5(XyBigInt *b, int exp5) {
    static const uint32_t pow5_tbl[14] = {
        1U, 5U, 25U, 125U, 625U, 3125U, 15625U, 78125U, 390625U,
        1953125U, 9765625U, 48828125U, 244140625U, 1220703125U
    };
    while (exp5 >= 13) {
        xy_bi_mul_u32(b, pow5_tbl[13]);
        exp5 -= 13;
    }
    if (exp5 > 0) {
        xy_bi_mul_u32(b, pow5_tbl[exp5]);
    }
}

static void xy_bi_shl(XyBigInt *b, int bits) {
    if (b->len == 0 || bits <= 0) return;
    int word_shift = bits / 32;
    int bit_shift = bits % 32;
    if (bit_shift == 0) {
        if (b->len + word_shift > XY_BI_CAP) {
            xylem_trap("float format overflow");
        }
        for (int i = b->len - 1; i >= 0; i--) {
            b->limbs[i + word_shift] = b->limbs[i];
        }
        for (int i = 0; i < word_shift; i++) {
            b->limbs[i] = 0;
        }
        b->len += word_shift;
    } else {
        int old_len = b->len;
        uint32_t top = b->limbs[old_len - 1] >> (32 - bit_shift);
        int new_len = old_len + word_shift + (top != 0 ? 1 : 0);
        if (new_len > XY_BI_CAP) {
            xylem_trap("float format overflow");
        }
        if (top != 0) {
            b->limbs[old_len + word_shift] = top;
        }
        for (int i = old_len - 1; i >= 0; i--) {
            uint32_t cur = b->limbs[i];
            uint32_t next_low = (i > 0) ? (b->limbs[i - 1] >> (32 - bit_shift)) : 0;
            b->limbs[i + word_shift] = (cur << bit_shift) | next_low;
        }
        for (int i = 0; i < word_shift; i++) {
            b->limbs[i] = 0;
        }
        b->len = new_len;
    }
}

static int xy_bi_cmp(const XyBigInt *a, const XyBigInt *b) {
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    for (int i = a->len - 1; i >= 0; i--) {
        if (a->limbs[i] != b->limbs[i]) return (a->limbs[i] < b->limbs[i]) ? -1 : 1;
    }
    return 0;
}

static void xy_bi_add(XyBigInt *dst, const XyBigInt *a, const XyBigInt *b) {
    int max_len = (a->len > b->len) ? a->len : b->len;
    uint64_t carry = 0;
    for (int i = 0; i < max_len; i++) {
        uint64_t av = (i < a->len) ? (uint64_t)a->limbs[i] : 0;
        uint64_t bv = (i < b->len) ? (uint64_t)b->limbs[i] : 0;
        uint64_t sum = av + bv + carry;
        dst->limbs[i] = (uint32_t)(sum & 0xFFFFFFFFULL);
        carry = sum >> 32;
    }
    dst->len = max_len;
    if (carry != 0) {
        if (dst->len >= XY_BI_CAP) {
            xylem_trap("float format overflow");
        }
        dst->limbs[dst->len++] = (uint32_t)carry;
    }
}

/* Assumes a >= b. Computes a -= b. */
static void xy_bi_sub_inplace(XyBigInt *a, const XyBigInt *b) {
    int64_t borrow = 0;
    for (int i = 0; i < a->len; i++) {
        int64_t av = (int64_t)a->limbs[i];
        int64_t bv = (i < b->len) ? (int64_t)b->limbs[i] : 0;
        int64_t diff = av - bv - borrow;
        if (diff < 0) {
            diff += ((int64_t)1 << 32);
            borrow = 1;
        } else {
            borrow = 0;
        }
        a->limbs[i] = (uint32_t)diff;
    }
    while (a->len > 0 && a->limbs[a->len - 1] == 0) {
        a->len--;
    }
}

static bool xy_bi_high_cond(const XyBigInt *r, const XyBigInt *mp, const XyBigInt *s, bool is_even) {
    XyBigInt sum;
    xy_bi_add(&sum, r, mp);
    int c = xy_bi_cmp(&sum, s);
    return is_even ? (c >= 0) : (c > 0);
}

static int64_t xy_format_finite_double(double v, char out[64]) {
    uint64_t bits = 0;
    memcpy(&bits, &v, sizeof(bits));
    bool sign = (bits >> 63) != 0;
    int exp_bits = (int)((bits >> 52) & 0x7FFU);
    uint64_t mant_bits = bits & 0xFFFFFFFFFFFFFULL;
    if (exp_bits == 0x7FF) {
        const char *s = (mant_bits != 0) ? "NaN" : (sign ? "-Inf" : "Inf");
        size_t n = strlen(s);
        memcpy(out, s, n + 1);
        return (int64_t)n;
    }
    if (exp_bits == 0 && mant_bits == 0) {
        memcpy(out, "0.0", 4);
        return 3;
    }
    uint64_t m;
    int e2;
    bool lower_closer;
    if (exp_bits == 0) {
        m = mant_bits;
        e2 = -1074;
        lower_closer = false;
    } else {
        m = (1ULL << 52) | mant_bits;
        e2 = exp_bits - 1075;
        lower_closer = (mant_bits == 0 && exp_bits > 1);
    }
    bool is_even = ((m & 1ULL) == 0);
    int r2, s2, mp2, mm2;
    if (e2 >= 0) {
        if (lower_closer) { r2 = e2 + 2; s2 = 2; mp2 = e2 + 1; mm2 = e2; }
        else              { r2 = e2 + 1; s2 = 1; mp2 = e2;     mm2 = e2; }
    } else {
        if (lower_closer) { r2 = 2; s2 = -e2 + 2; mp2 = 1; mm2 = 0; }
        else              { r2 = 1; s2 = -e2 + 1; mp2 = 0; mm2 = 0; }
    }
    int bit_len = 0;
    for (uint64_t tmp = m; tmp != 0; tmp >>= 1) bit_len++;
    int e_msb = (bit_len - 1) + e2;
    int64_t prod = (int64_t)e_msb * 78913;
    int k0 = (int)(prod >= 0 ? (prod / 262144) : -(((-prod) + 262143) / 262144));
    int r5 = 0, s5 = 0;
    if (k0 >= 0) {
        s5 = k0;
        s2 += k0;
    } else {
        int nk = -k0;
        r5 = nk;
        r2 += nk;
        mp2 += nk;
        mm2 += nk;
    }
    int min2 = r2;
    if (s2 < min2) min2 = s2;
    if (mp2 < min2) min2 = mp2;
    if (mm2 < min2) min2 = mm2;

    XyBigInt r, s, mp, mm;
    xy_bi_set_u64(&r, m);  xy_bi_mul_pow5(&r, r5);  xy_bi_shl(&r, r2 - min2);
    xy_bi_set_u64(&s, 1);  xy_bi_mul_pow5(&s, s5);  xy_bi_shl(&s, s2 - min2);
    xy_bi_set_u64(&mp, 1); xy_bi_mul_pow5(&mp, r5); xy_bi_shl(&mp, mp2 - min2);
    xy_bi_set_u64(&mm, 1); xy_bi_mul_pow5(&mm, r5); xy_bi_shl(&mm, mm2 - min2);

    int dec_exp = k0;
    for (int iter = 0; iter < 8; iter++) {
        XyBigInt r10 = r, mp10 = mp;
        xy_bi_mul_u32(&r10, 10);
        xy_bi_mul_u32(&mp10, 10);
        if (!xy_bi_high_cond(&r10, &mp10, &s, is_even)) {
            r = r10;
            mp = mp10;
            xy_bi_mul_u32(&mm, 10);
            dec_exp--;
        } else {
            break;
        }
    }
    for (int iter = 0; iter < 8; iter++) {
        if (xy_bi_high_cond(&r, &mp, &s, is_even)) {
            xy_bi_mul_u32(&s, 10);
            dec_exp++;
        } else {
            break;
        }
    }

    char digs[24];
    int ndigs = 0;
    for (int step = 0; step < 24; step++) {
        xy_bi_mul_u32(&r, 10);
        xy_bi_mul_u32(&mp, 10);
        xy_bi_mul_u32(&mm, 10);
        int q = 0;
        while (xy_bi_cmp(&r, &s) >= 0) {
            xy_bi_sub_inplace(&r, &s);
            q++;
        }
        int cmp_low = xy_bi_cmp(&r, &mm);
        bool low = is_even ? (cmp_low <= 0) : (cmp_low < 0);
        bool high = xy_bi_high_cond(&r, &mp, &s, is_even);
        if (!low && !high) {
            digs[ndigs++] = (char)('0' + q);
        } else if (low && !high) {
            digs[ndigs++] = (char)('0' + q);
            break;
        } else if (!low && high) {
            digs[ndigs++] = (char)('0' + q + 1);
            break;
        } else {
            XyBigInt r2x = r;
            xy_bi_shl(&r2x, 1);
            int c2 = xy_bi_cmp(&r2x, &s);
            int d = (c2 < 0) ? q : ((c2 > 0) ? (q + 1) : ((q % 2 == 0) ? q : (q + 1)));
            digs[ndigs++] = (char)('0' + d);
            break;
        }
    }

    int pos = 0;
    if (sign) out[pos++] = '-';
    int exp = dec_exp - 1;
    if (exp >= -4 && exp < 16) {
        if (dec_exp <= 0) {
            out[pos++] = '0';
            out[pos++] = '.';
            for (int i = 0; i < -dec_exp; i++) out[pos++] = '0';
            for (int i = 0; i < ndigs; i++) out[pos++] = digs[i];
        } else if (dec_exp < ndigs) {
            for (int i = 0; i < dec_exp; i++) out[pos++] = digs[i];
            out[pos++] = '.';
            for (int i = dec_exp; i < ndigs; i++) out[pos++] = digs[i];
        } else {
            for (int i = 0; i < ndigs; i++) out[pos++] = digs[i];
            for (int i = ndigs; i < dec_exp; i++) out[pos++] = '0';
            out[pos++] = '.';
            out[pos++] = '0';
        }
    } else {
        out[pos++] = digs[0];
        if (ndigs > 1) {
            out[pos++] = '.';
            for (int i = 1; i < ndigs; i++) out[pos++] = digs[i];
        }
        out[pos++] = 'e';
        int en = snprintf(out + pos, (size_t)(64 - pos), "%d", exp);
        if (en < 0 || pos + en >= 64) {
            xylem_trap("format error");
        }
        pos += en;
    }
    out[pos] = '\0';
    return (int64_t)pos;
}

XyString *xylem_debug_float(double v) {
    char buf[64];
    int64_t len = xy_format_finite_double(v, buf);
    return xylem_str_from_lit((const uint8_t *)buf, len);
}

XyString *xylem_debug_vec2(float x, float y) {
    char bx[64], by[64];
    (void)xy_format_finite_double((double)x, bx);
    (void)xy_format_finite_double((double)y, by);
    return xylem_str_format("Vec2(%s, %s)", bx, by);
}

XyString *xylem_debug_vec3(float x, float y, float z) {
    char bx[64], by[64], bz[64];
    (void)xy_format_finite_double((double)x, bx);
    (void)xy_format_finite_double((double)y, by);
    (void)xy_format_finite_double((double)z, bz);
    return xylem_str_format("Vec3(%s, %s, %s)", bx, by, bz);
}

XyString *xylem_debug_vec4(float x, float y, float z, float w) {
    char bx[64], by[64], bz[64], bw[64];
    (void)xy_format_finite_double((double)x, bx);
    (void)xy_format_finite_double((double)y, by);
    (void)xy_format_finite_double((double)z, bz);
    (void)xy_format_finite_double((double)w, bw);
    return xylem_str_format("Vec4(%s, %s, %s, %s)", bx, by, bz, bw);
}

XyString *xylem_debug_char(uint32_t cp) {
    uint8_t buf[8];
    int n = 0;
    buf[n++] = '\'';
    if (cp <= 0x7FU) {
        buf[n++] = (uint8_t)cp;
    } else if (cp <= 0x7FFU) {
        buf[n++] = (uint8_t)(0xC0U | (cp >> 6));
        buf[n++] = (uint8_t)(0x80U | (cp & 0x3FU));
    } else if (cp <= 0xFFFFU) {
        buf[n++] = (uint8_t)(0xE0U | (cp >> 12));
        buf[n++] = (uint8_t)(0x80U | ((cp >> 6) & 0x3FU));
        buf[n++] = (uint8_t)(0x80U | (cp & 0x3FU));
    } else {
        buf[n++] = (uint8_t)(0xF0U | (cp >> 18));
        buf[n++] = (uint8_t)(0x80U | ((cp >> 12) & 0x3FU));
        buf[n++] = (uint8_t)(0x80U | ((cp >> 6) & 0x3FU));
        buf[n++] = (uint8_t)(0x80U | (cp & 0x3FU));
    }
    buf[n++] = '\'';
    return xylem_str_from_lit(buf, (int64_t)n);
}

XyString *xylem_debug_quote_bytes(const uint8_t *ptr, int64_t len) {
    int64_t extra = 2;
    for (int64_t i = 0; i < len; i++) {
        uint8_t c = ptr[i];
        if (c == '"' || c == '\\' || c == '\n' || c == '\r' || c == '\t') {
            extra++;
        }
    }
    int64_t out_len = xylem_checked_add_i64(len, extra, "debug string overflow");
    uint8_t *buf = (uint8_t *)xylem_alloc(out_len);
    int64_t pos = 0;
    buf[pos++] = '"';
    for (int64_t i = 0; i < len; i++) {
        uint8_t c = ptr[i];
        if (c == '"') { buf[pos++] = '\\'; buf[pos++] = '"'; }
        else if (c == '\\') { buf[pos++] = '\\'; buf[pos++] = '\\'; }
        else if (c == '\n') { buf[pos++] = '\\'; buf[pos++] = 'n'; }
        else if (c == '\r') { buf[pos++] = '\\'; buf[pos++] = 'r'; }
        else if (c == '\t') { buf[pos++] = '\\'; buf[pos++] = 't'; }
        else { buf[pos++] = c; }
    }
    buf[pos++] = '"';
    XyString *s = xylem_str_from_lit(buf, pos);
    xylem_free(buf);
    return s;
}

XyString *xylem_debug_quote_str(const XyString *s) {
    return xylem_debug_quote_bytes(s->data, s->len);
}

XyString *xylem_debug_handle2(int64_t kind, int64_t idx) {
    const char *pfx = (kind == 0) ? "ArenaId" : "GcId";
    return xylem_str_format("%s(%" PRId64 ")", pfx, idx);
}

XyString *xylem_debug_handle3(int64_t kind, int64_t idx, int64_t gen) {
    const char *pfx = (kind == 0) ? "SlotId" : "CompactSlotId";
    return xylem_str_format("%s(%" PRId64 "@%" PRId64 ")", pfx, idx, gen);
}

/* ============================================================================
 * Pure Strict Finite Decimal Float Parsing (`Float.parse`)
 * ============================================================================ */

bool xylem_float_parse(const uint8_t *ptr, int64_t len, double *out_val) {
    if (ptr == NULL || len <= 0) {
        return false;
    }
    int64_t i = 0;
    if (ptr[i] == '+' || ptr[i] == '-') {
        i++;
    }
    bool has_digit = false;
    while (i < len && ptr[i] >= '0' && ptr[i] <= '9') {
        has_digit = true;
        i++;
    }
    if (i < len && ptr[i] == '.') {
        i++;
        while (i < len && ptr[i] >= '0' && ptr[i] <= '9') {
            has_digit = true;
            i++;
        }
    }
    if (!has_digit) {
        return false;
    }
    if (i < len && (ptr[i] == 'e' || ptr[i] == 'E')) {
        i++;
        if (i < len && (ptr[i] == '+' || ptr[i] == '-')) {
            i++;
        }
        bool has_exp = false;
        while (i < len && ptr[i] >= '0' && ptr[i] <= '9') {
            has_exp = true;
            i++;
        }
        if (!has_exp) {
            return false;
        }
    }
    if (i != len) {
        return false;
    }
    char stack_buf[128];
    char *tmp = stack_buf;
    bool heap_tmp = false;
    if (len >= (int64_t)sizeof(stack_buf)) {
        tmp = (char *)xylem_alloc(xylem_checked_add_i64(len, 1, "float parse buffer overflow"));
        heap_tmp = true;
    }
    memcpy(tmp, ptr, (size_t)len);
    tmp[len] = '\0';
    errno = 0;
    char *end = NULL;
    double v = strtod(tmp, &end);
    bool ok = (end == tmp + len) && isfinite(v);
    if (heap_tmp) {
        xylem_free(tmp);
    }
    if (!ok) {
        return false;
    }
    *out_val = v;
    return true;
}

/* ============================================================================
 * Layer 3 OS / CLI Shell Runtime (`Console`, `File`, `Dir`, `Process`, `Env`, `Time`)
 * ============================================================================ */

void xylem_console_print_raw(const XyString *s) {
    if (s->len > 0) {
        (void)fwrite(s->data, 1, (size_t)s->len, stdout);
    }
    fflush(stdout);
}

void xylem_console_eprint(const XyString *s) {
    if (s->len > 0) {
        (void)fwrite(s->data, 1, (size_t)s->len, stderr);
    }
    fputc('\n', stderr);
    fflush(stderr);
}

void xylem_console_eprint_raw(const XyString *s) {
    if (s->len > 0) {
        (void)fwrite(s->data, 1, (size_t)s->len, stderr);
    }
    fflush(stderr);
}

void *xylem_file_open_append(const XyString *path, int64_t *out_err) {
    if (path->len > 0 && memchr(path->data, '\0', (size_t)path->len) != NULL) {
        *out_err = (int64_t)EINVAL;
        return NULL;
    }
    errno = 0;
    FILE *fp = fopen((const char *)path->data, "ab");
    if (fp == NULL) {
        *out_err = (errno > 0) ? (int64_t)errno : 1;
        return NULL;
    }
    atomic_fetch_add_explicit(&g_live_files, 1, memory_order_relaxed);
    *out_err = 0;
    return (void *)fp;
}

XyArray *xylem_file_read_bytes(void *fp_raw, int64_t *out_err) {
    FILE *fp = (FILE *)fp_raw;
    int64_t cap = 256;
    int64_t len = 0;
    uint8_t *buf = (uint8_t *)xylem_alloc(cap);
    for (;;) {
        if (len == cap) {
            if (cap > INT64_MAX / 2) {
                xylem_free(buf);
                xylem_trap("file readBytes buffer overflow");
            }
            int64_t new_cap = cap * 2;
            uint8_t *nb = (uint8_t *)xylem_alloc(new_cap);
            memcpy(nb, buf, (size_t)len);
            xylem_free(buf);
            buf = nb;
            cap = new_cap;
        }
        errno = 0;
        size_t n = fread(buf + len, 1, (size_t)(cap - len), fp);
        len += (int64_t)n;
        if (n == 0) {
            if (ferror(fp)) {
                int saved_errno = errno;
                xylem_free(buf);
                *out_err = (saved_errno > 0) ? (int64_t)saved_errno : 1;
                return NULL;
            }
            break;
        }
    }
    XyArray *arr = xylem_arr_new(1, len);
    if (len > 0) {
        memcpy(arr->data, buf, (size_t)len);
        arr->len = len;
    }
    xylem_free(buf);
    *out_err = 0;
    return arr;
}

int64_t xylem_file_write_bytes(void *fp_raw, const XyArray *bytes) {
    FILE *fp = (FILE *)fp_raw;
    if (bytes->len > 0) {
        errno = 0;
        size_t written = fwrite(bytes->data, 1, (size_t)bytes->len, fp);
        if (written != (size_t)bytes->len) {
            return (errno > 0) ? (int64_t)errno : 1;
        }
    }
    errno = 0;
    if (fflush(fp) != 0) {
        return (errno > 0) ? (int64_t)errno : 1;
    }
    return 0;
}

bool xylem_file_exists(const XyString *path) {
    if (path->len == 0 || memchr(path->data, '\0', (size_t)path->len) != NULL) {
        return false;
    }
    struct stat st;
    return stat((const char *)path->data, &st) == 0;
}

int64_t xylem_file_remove(const XyString *path) {
    if (path->len == 0 || memchr(path->data, '\0', (size_t)path->len) != NULL) {
        return (int64_t)EINVAL;
    }
    errno = 0;
    if (unlink((const char *)path->data) == 0) {
        return 0;
    }
    int saved = errno;
    if (saved == EISDIR || saved == EPERM) {
        errno = 0;
        if (rmdir((const char *)path->data) == 0) {
            return 0;
        }
        saved = errno;
    }
    return (saved > 0) ? (int64_t)saved : 1;
}

static void xylem_free_str_array_partial(XyArray *arr) {
    XyString **elems = (XyString **)arr->data;
    for (int64_t i = 0; i < arr->len; i++) {
        xylem_str_free(elems[i]);
    }
    xylem_arr_free(arr);
}

static int xylem_qsort_str_cmp(const void *a, const void *b) {
    const XyString *sa = *(const XyString *const *)a;
    const XyString *sb = *(const XyString *const *)b;
    /* xylem_str_cmp returns Xylem Ordering tag (LT=0, EQ=1, GT=2); convert to C qsort (-1, 0, +1). */
    return (int)xylem_str_cmp(sa, sb) - 1;
}

XyArray *xylem_dir_list(const XyString *path, int64_t *out_err) {
    if (path->len == 0 || memchr(path->data, '\0', (size_t)path->len) != NULL) {
        *out_err = (int64_t)EINVAL;
        return NULL;
    }
    errno = 0;
    DIR *dir = opendir((const char *)path->data);
    if (dir == NULL) {
        *out_err = (errno > 0) ? (int64_t)errno : 1;
        return NULL;
    }
    XyArray *arr = xylem_arr_new((int64_t)sizeof(XyString *), 8);
    for (;;) {
        errno = 0;
        struct dirent *ent = readdir(dir);
        if (ent == NULL) {
            int saved = errno;
            closedir(dir);
            if (saved != 0) {
                xylem_free_str_array_partial(arr);
                *out_err = (int64_t)saved;
                return NULL;
            }
            break;
        }
        if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) {
            continue;
        }
        int64_t nlen = (int64_t)strlen(ent->d_name);
        int64_t bad = xylem_utf8_validate((const uint8_t *)ent->d_name, nlen);
        if (bad >= 0) {
            closedir(dir);
            xylem_free_str_array_partial(arr);
            *out_err = (bad == INT64_MAX) ? INT64_MIN : -(bad + 1);
            return NULL;
        }
        XyString *s = xylem_str_from_lit((const uint8_t *)ent->d_name, nlen);
        XyString **slot = (XyString **)xylem_arr_push_slot(arr);
        *slot = s;
    }
    if (arr->len > 1) {
        qsort(arr->data, (size_t)arr->len, sizeof(XyString *), xylem_qsort_str_cmp);
    }
    *out_err = 0;
    return arr;
}

int64_t xylem_dir_create_all(const XyString *path) {
    if (path->len == 0 || memchr(path->data, '\0', (size_t)path->len) != NULL) {
        return (int64_t)EINVAL;
    }
    char *buf = (char *)xylem_alloc(xylem_checked_add_i64(path->len, 1, "dir path overflow"));
    memcpy(buf, path->data, (size_t)path->len);
    buf[path->len] = '\0';
    int64_t len = path->len;
    while (len > 1 && buf[len - 1] == '/') {
        buf[--len] = '\0';
    }
    for (int64_t i = 1; i <= len; i++) {
        if (buf[i] == '/' || buf[i] == '\0') {
            char saved_c = buf[i];
            buf[i] = '\0';
            if (buf[0] != '\0') {
                errno = 0;
                if (mkdir(buf, 0755) != 0) {
                    int e = errno;
                    if (e == EEXIST) {
                        struct stat st;
                        if (stat(buf, &st) != 0 || !S_ISDIR(st.st_mode)) {
                            xylem_free(buf);
                            return (int64_t)ENOTDIR;
                        }
                    } else {
                        xylem_free(buf);
                        return (e > 0) ? (int64_t)e : 1;
                    }
                }
            }
            buf[i] = saved_c;
        }
    }
    xylem_free(buf);
    return 0;
}

static int64_t xylem_remove_all_rec(const char *cpath, int depth) {
    if (depth > 512) {
        return (int64_t)ELOOP;
    }
    struct stat st;
    errno = 0;
    if (lstat(cpath, &st) != 0) {
        int e = errno;
        return (e > 0) ? (int64_t)e : 1;
    }
    if (!S_ISDIR(st.st_mode)) {
        errno = 0;
        if (unlink(cpath) != 0) {
            int e = errno;
            return (e > 0) ? (int64_t)e : 1;
        }
        return 0;
    }
    errno = 0;
    DIR *d = opendir(cpath);
    if (!d) {
        int e = errno;
        return (e > 0) ? (int64_t)e : 1;
    }
    size_t base_len = strlen(cpath);
    int64_t first_err = 0;
    struct dirent *ent;
    while ((ent = readdir(d)) != NULL) {
        if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) {
            continue;
        }
        size_t name_len = strlen(ent->d_name);
        size_t need = base_len + 1 + name_len + 1;
        char *child = (char *)xylem_alloc((int64_t)need);
        memcpy(child, cpath, base_len);
        size_t pos = base_len;
        if (pos == 0 || child[pos - 1] != '/') {
            child[pos++] = '/';
        }
        memcpy(child + pos, ent->d_name, name_len);
        child[pos + name_len] = '\0';
        int64_t rc = xylem_remove_all_rec(child, depth + 1);
        xylem_free(child);
        if (rc != 0 && first_err == 0) {
            first_err = rc;
            break;
        }
    }
    closedir(d);
    if (first_err != 0) {
        return first_err;
    }
    errno = 0;
    if (rmdir(cpath) != 0) {
        int e = errno;
        return (e > 0) ? (int64_t)e : 1;
    }
    return 0;
}

int64_t xylem_dir_remove_all(const XyString *path) {
    if (path->len == 0 || memchr(path->data, '\0', (size_t)path->len) != NULL) {
        return (int64_t)EINVAL;
    }
    char *buf = (char *)xylem_alloc(xylem_checked_add_i64(path->len, 1, "dir path overflow"));
    memcpy(buf, path->data, (size_t)path->len);
    buf[path->len] = '\0';
    int64_t len = path->len;
    while (len > 1 && buf[len - 1] == '/') {
        buf[--len] = '\0';
    }
    if (strcmp(buf, "/") == 0) {
        xylem_free(buf);
        return (int64_t)EINVAL;
    }
    int64_t rc = xylem_remove_all_rec(buf, 0);
    xylem_free(buf);
    return rc;
}

XyString *xylem_dir_cwd(int64_t *out_err) {
    *out_err = 0;
    size_t cap = 1024;
    for (;;) {
        char *buf = (char *)xylem_alloc((int64_t)cap);
        errno = 0;
        if (getcwd(buf, cap) != NULL) {
            int64_t len = (int64_t)strlen(buf);
            int64_t bad = xylem_utf8_validate((const uint8_t *)buf, len);
            if (bad >= 0) {
                xylem_free(buf);
                *out_err = (bad == INT64_MAX) ? INT64_MIN : -(bad + 1);
                return NULL;
            }
            XyString *s = xylem_str_from_lit((const uint8_t *)buf, len);
            xylem_free(buf);
            return s;
        }
        int e = errno;
        xylem_free(buf);
        if (e == ERANGE && cap < (1024u * 1024u)) {
            cap *= 2;
            continue;
        }
        *out_err = (e > 0) ? (int64_t)e : 1;
        return NULL;
    }
}

bool xylem_file_is_dir(const XyString *path) {
    if (path->len == 0 || memchr(path->data, '\0', (size_t)path->len) != NULL) {
        return false;
    }
    struct stat st;
    if (stat((const char *)path->data, &st) != 0) {
        return false;
    }
    return S_ISDIR(st.st_mode) != 0;
}

int64_t xylem_file_stat(
    const XyString *path,
    uint8_t *out_is_file,
    uint8_t *out_is_dir,
    uint8_t *out_is_symlink,
    int64_t *out_size,
    int64_t *out_mtime_ms) {
    *out_is_file = 0;
    *out_is_dir = 0;
    *out_is_symlink = 0;
    *out_size = 0;
    *out_mtime_ms = 0;
    if (path->len == 0 || memchr(path->data, '\0', (size_t)path->len) != NULL) {
        return (int64_t)EINVAL;
    }
    struct stat lst;
    errno = 0;
    if (lstat((const char *)path->data, &lst) != 0) {
        return (errno > 0) ? (int64_t)errno : 1;
    }
    bool is_sym = (S_ISLNK(lst.st_mode) != 0);
    struct stat eff = lst;
    if (is_sym) {
        struct stat tst;
        if (stat((const char *)path->data, &tst) == 0) {
            eff = tst;
        }
    }
    *out_is_file = (S_ISREG(eff.st_mode) != 0) ? 1 : 0;
    *out_is_dir = (S_ISDIR(eff.st_mode) != 0) ? 1 : 0;
    *out_is_symlink = is_sym ? 1 : 0;
    *out_size = (int64_t)eff.st_size;
#if defined(__APPLE__)
    *out_mtime_ms = (int64_t)eff.st_mtimespec.tv_sec * 1000LL + (int64_t)(eff.st_mtimespec.tv_nsec / 1000000LL);
#else
    *out_mtime_ms = (int64_t)eff.st_mtim.tv_sec * 1000LL + (int64_t)(eff.st_mtim.tv_nsec / 1000000LL);
#endif
    return 0;
}

int64_t xylem_file_seek(void *fp_raw, int64_t offset, int64_t *out_pos) {
    *out_pos = 0;
    if (offset < 0) {
        return (int64_t)EINVAL;
    }
    FILE *fp = (FILE *)fp_raw;
    errno = 0;
    if (fseeko(fp, (off_t)offset, SEEK_SET) != 0) {
        return (errno > 0) ? (int64_t)errno : 1;
    }
    off_t cur = ftello(fp);
    if (cur < 0) {
        return (errno > 0) ? (int64_t)errno : 1;
    }
    *out_pos = (int64_t)cur;
    return 0;
}

XyArray *xylem_process_args(int64_t *out_err) {
    int64_t count = (g_xylem_argc > 0 && g_xylem_argv != NULL) ? (int64_t)g_xylem_argc : 0;
    XyArray *arr = xylem_arr_new((int64_t)sizeof(XyString *), count);
    for (int64_t i = 0; i < count; i++) {
        const char *a = g_xylem_argv[i] ? g_xylem_argv[i] : "";
        int64_t alen = (int64_t)strlen(a);
        int64_t bad = xylem_utf8_validate((const uint8_t *)a, alen);
        if (bad >= 0) {
            xylem_free_str_array_partial(arr);
            *out_err = (bad == INT64_MAX) ? INT64_MIN : -(bad + 1);
            return NULL;
        }
        XyString *s = xylem_str_from_lit((const uint8_t *)a, alen);
        XyString **slot = (XyString **)xylem_arr_push_slot(arr);
        *slot = s;
    }
    *out_err = 0;
    return arr;
}

XyString *xylem_env_get(const XyString *key, uint8_t *out_found, int64_t *out_err) {
    if (key->len == 0 || memchr(key->data, '\0', (size_t)key->len) != NULL) {
        *out_found = 0;
        *out_err = (int64_t)EINVAL;
        return NULL;
    }
    const char *val = getenv((const char *)key->data);
    if (val == NULL) {
        *out_found = 0;
        *out_err = 0;
        return NULL;
    }
    int64_t vlen = (int64_t)strlen(val);
    int64_t bad = xylem_utf8_validate((const uint8_t *)val, vlen);
    if (bad >= 0) {
        *out_found = 0;
        *out_err = (bad == INT64_MAX) ? INT64_MIN : -(bad + 1);
        return NULL;
    }
    *out_found = 1;
    *out_err = 0;
    return xylem_str_from_lit((const uint8_t *)val, vlen);
}

XyArray *xylem_env_all(int64_t *out_err) {
    *out_err = 0;
    char **env = xy_get_environ();
    int64_t count = 0;
    if (env != NULL) {
        while (env[count] != NULL) count++;
    }
    typedef struct { XyString *k; XyString *v; } XyMutStrPair;
    XyArray *arr = xylem_arr_new((int64_t)sizeof(XyMutStrPair), count);
    for (int64_t i = 0; i < count; i++) {
        const char *entry = env[i];
        const char *eq = strchr(entry, '=');
        const char *kptr = entry;
        int64_t klen = eq ? (int64_t)(eq - entry) : (int64_t)strlen(entry);
        const char *vptr = eq ? (eq + 1) : "";
        int64_t vlen = (int64_t)strlen(vptr);
        int64_t bad_k = xylem_utf8_validate((const uint8_t *)kptr, klen);
        int64_t bad_v = (bad_k < 0) ? xylem_utf8_validate((const uint8_t *)vptr, vlen) : -1;
        if (bad_k >= 0 || bad_v >= 0) {
            int64_t bad = (bad_k >= 0) ? bad_k : bad_v;
            XyMutStrPair *ps = (XyMutStrPair *)arr->data;
            for (int64_t j = 0; j < arr->len; j++) {
                xylem_str_free(ps[j].k);
                xylem_str_free(ps[j].v);
            }
            xylem_arr_free(arr);
            *out_err = (bad == INT64_MAX) ? INT64_MIN : -(bad + 1);
            return NULL;
        }
        XyMutStrPair *slot = (XyMutStrPair *)xylem_arr_push_slot(arr);
        slot->k = xylem_str_from_lit((const uint8_t *)kptr, klen);
        slot->v = xylem_str_from_lit((const uint8_t *)vptr, vlen);
    }
    return arr;
}

static bool xylem_buf_append(uint8_t **buf, int64_t *len, int64_t *cap, const uint8_t *src, size_t n) {
    if (n == 0) return true;
    int64_t need = xylem_checked_add_i64(*len, (int64_t)n, "process output overflow");
    if (need > *cap) {
        int64_t ncap = (*cap == 0) ? 256 : *cap;
        while (ncap < need) {
            if (ncap > INT64_MAX / 2) {
                ncap = need;
                break;
            }
            ncap *= 2;
        }
        uint8_t *nb = (uint8_t *)xylem_alloc(ncap);
        if (*len > 0 && *buf != NULL) {
            memcpy(nb, *buf, (size_t)*len);
        }
        xylem_free(*buf);
        *buf = nb;
        *cap = ncap;
    }
    memcpy(*buf + *len, src, n);
    *len = need;
    return true;
}

static int64_t xy_status_to_exit_code(int status) {
    if (WIFEXITED(status)) {
        return (int64_t)WEXITSTATUS(status);
    } else if (WIFSIGNALED(status)) {
        return (int64_t)(128 + WTERMSIG(status));
    }
    return 1;
}

static int64_t xy_process_kill_group_and_reap(pid_t pid) {
    /* Terminate entire child process group (`-pid`), including backgrounded grandchildren. */
    (void)kill(-pid, SIGTERM);
    int status = 0;
    for (int attempt = 0; attempt < 25; attempt++) {
        pid_t w = waitpid(pid, &status, WNOHANG);
        if (w == pid) {
            return xy_status_to_exit_code(status);
        }
        if (w < 0 && errno == ECHILD) {
            return 1;
        }
        struct timespec ts;
        ts.tv_sec = 0;
        ts.tv_nsec = 2000000L; /* 2ms */
        nanosleep(&ts, NULL);
    }
    (void)kill(-pid, SIGKILL);
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    return xy_status_to_exit_code(status);
}

static pthread_once_t g_xy_sigpipe_once = PTHREAD_ONCE_INIT;
static void xy_ignore_sigpipe_init(void) {
    (void)signal(SIGPIPE, SIG_IGN);
}

static void xy_set_cloexec(int fd) {
    if (fd >= 0) {
        (void)fcntl(fd, F_SETFD, FD_CLOEXEC);
    }
}

static void xy_set_nonblock(int fd) {
    if (fd >= 0) {
        int fl = fcntl(fd, F_GETFL, 0);
        if (fl >= 0) {
            (void)fcntl(fd, F_SETFL, fl | O_NONBLOCK);
        }
    }
}

static void xy_dup2_keep_open(int src_fd, int dst_fd) {
    if (src_fd == dst_fd) {
        int fl = fcntl(dst_fd, F_GETFD, 0);
        if (fl >= 0) {
            (void)fcntl(dst_fd, F_SETFD, fl & ~FD_CLOEXEC);
        }
    } else {
        (void)dup2(src_fd, dst_fd);
    }
}

typedef struct {
    const XyString *k;
    const XyString *v;
} XyStrPair;

static int64_t xy_build_envp(
    const XyArray *extra_env,
    char ***out_envp,
    char ***out_owned_strs,
    int64_t *out_owned_cnt) {
    *out_envp = NULL;
    *out_owned_strs = NULL;
    *out_owned_cnt = 0;
    if (extra_env == NULL || extra_env->len == 0) {
        return 0;
    }
    const XyStrPair *pairs = (const XyStrPair *)extra_env->data;
    for (int64_t i = 0; i < extra_env->len; i++) {
        const XyString *k = pairs[i].k;
        const XyString *v = pairs[i].v;
        if (k->len == 0 || memchr(k->data, '\0', (size_t)k->len) != NULL ||
            memchr(k->data, '=', (size_t)k->len) != NULL) {
            return (int64_t)EINVAL;
        }
        if (v->len > 0 && memchr(v->data, '\0', (size_t)v->len) != NULL) {
            return (int64_t)EINVAL;
        }
    }
    char **cur = xy_get_environ();
    int64_t base_cnt = 0;
    if (cur != NULL) {
        while (cur[base_cnt] != NULL) base_cnt++;
    }
    int64_t max_slots = xylem_checked_add_i64(
        xylem_checked_add_i64(base_cnt, extra_env->len, "envp overflow"),
        1,
        "envp overflow");
    char **envp = (char **)xylem_alloc(xylem_checked_mul_i64(max_slots, (int64_t)sizeof(char *), "envp overflow"));
    char **owned = (char **)xylem_alloc(xylem_checked_mul_i64(extra_env->len, (int64_t)sizeof(char *), "envp overflow"));
    int64_t out_idx = 0;
    for (int64_t i = 0; i < base_cnt; i++) {
        const char *entry = cur[i];
        const char *eq = strchr(entry, '=');
        size_t klen = eq ? (size_t)(eq - entry) : strlen(entry);
        bool overridden = false;
        for (int64_t j = 0; j < extra_env->len; j++) {
            if ((size_t)pairs[j].k->len == klen && memcmp(entry, pairs[j].k->data, klen) == 0) {
                overridden = true;
                break;
            }
        }
        if (!overridden) {
            envp[out_idx++] = cur[i];
        }
    }
    int64_t owned_cnt = 0;
    for (int64_t i = 0; i < extra_env->len; i++) {
        const XyString *k = pairs[i].k;
        const XyString *v = pairs[i].v;
        /* If a later entry in `extra_env` shares the same key, skip this earlier one so last wins. */
        bool shadowed = false;
        for (int64_t j = i + 1; j < extra_env->len; j++) {
            if (pairs[j].k->len == k->len && memcmp(pairs[j].k->data, k->data, (size_t)k->len) == 0) {
                shadowed = true;
                break;
            }
        }
        if (shadowed) continue;
        int64_t kv_len = xylem_checked_add_i64(
            xylem_checked_add_i64(k->len, v->len, "env entry overflow"),
            2,
            "env entry overflow");
        char *kv = (char *)xylem_alloc(kv_len);
        memcpy(kv, k->data, (size_t)k->len);
        kv[k->len] = '=';
        if (v->len > 0) {
            memcpy(kv + k->len + 1, v->data, (size_t)v->len);
        }
        kv[k->len + 1 + v->len] = '\0';
        owned[owned_cnt++] = kv;
        envp[out_idx++] = kv;
    }
    envp[out_idx] = NULL;
    *out_envp = envp;
    *out_owned_strs = owned;
    *out_owned_cnt = owned_cnt;
    return 0;
}

static void xy_free_envp(char **envp, char **owned, int64_t owned_cnt) {
    if (owned != NULL) {
        for (int64_t i = 0; i < owned_cnt; i++) {
            xylem_free(owned[i]);
        }
        xylem_free(owned);
    }
    if (envp != NULL) {
        xylem_free(envp);
    }
}

static int64_t xy_process_run_impl(
    const XyString *prog,
    const XyArray *args,
    XyCancel *cancel,
    bool has_timeout,
    int64_t timeout_ms,
    int64_t *out_code,
    XyString **out_stdout,
    XyString **out_stderr) {
    *out_code = 0;
    *out_stdout = NULL;
    *out_stderr = NULL;
    if (cancel != NULL && atomic_load_explicit(&cancel->cancelled, memory_order_acquire)) {
        return XY_IO_ERR_CANCELLED;
    }
    if (has_timeout && timeout_ms <= 0) {
        return XY_IO_ERR_TIMED_OUT;
    }
    if (prog->len == 0 || memchr(prog->data, '\0', (size_t)prog->len) != NULL) {
        return (int64_t)EINVAL;
    }
    XyString **arg_elems = (XyString **)args->data;
    for (int64_t i = 0; i < args->len; i++) {
        if (arg_elems[i]->len > 0 && memchr(arg_elems[i]->data, '\0', (size_t)arg_elems[i]->len) != NULL) {
            return (int64_t)EINVAL;
        }
    }
    int64_t deadline_ns = has_timeout ? xy_deadline_ns_from_ms(timeout_ms) : 0;

    int out_pipe[2] = {-1, -1};
    int err_pipe[2] = {-1, -1};
    int exec_pipe[2] = {-1, -1};
    if (pipe(out_pipe) != 0) return (errno > 0) ? (int64_t)errno : 1;
    if (pipe(err_pipe) != 0) {
        int e = errno;
        close(out_pipe[0]); close(out_pipe[1]);
        return (e > 0) ? (int64_t)e : 1;
    }
    if (pipe(exec_pipe) != 0) {
        int e = errno;
        close(out_pipe[0]); close(out_pipe[1]);
        close(err_pipe[0]); close(err_pipe[1]);
        return (e > 0) ? (int64_t)e : 1;
    }
    (void)fcntl(exec_pipe[1], F_SETFD, FD_CLOEXEC);

    int64_t argv_slots = xylem_checked_add_i64(args->len, 2, "process argv overflow");
    char **c_argv = (char **)xylem_alloc(xylem_checked_mul_i64(argv_slots, (int64_t)sizeof(char *), "process argv overflow"));
    c_argv[0] = (char *)prog->data;
    for (int64_t i = 0; i < args->len; i++) {
        c_argv[i + 1] = (char *)arg_elems[i]->data;
    }
    c_argv[args->len + 1] = NULL;

    pid_t pid = fork();
    if (pid < 0) {
        int e = errno;
        xylem_free(c_argv);
        close(out_pipe[0]); close(out_pipe[1]);
        close(err_pipe[0]); close(err_pipe[1]);
        close(exec_pipe[0]); close(exec_pipe[1]);
        return (e > 0) ? (int64_t)e : 1;
    }
    if (pid == 0) {
        /* Place child and any spawned grandchildren into an isolated process group. */
        (void)setpgid(0, 0);
        close(out_pipe[0]);
        close(err_pipe[0]);
        close(exec_pipe[0]);
        (void)dup2(out_pipe[1], STDOUT_FILENO);
        (void)dup2(err_pipe[1], STDERR_FILENO);
        close(out_pipe[1]);
        close(err_pipe[1]);
        execvp(c_argv[0], c_argv);
        int e = (errno > 0) ? errno : ENOENT;
        (void)write(exec_pipe[1], &e, sizeof(e));
        close(exec_pipe[1]);
        _exit(127);
    }

    (void)setpgid(pid, pid);
    xylem_free(c_argv);
    close(out_pipe[1]);
    close(err_pipe[1]);
    close(exec_pipe[1]);

    uint8_t *obuf = NULL;
    int64_t olen = 0, ocap = 0;
    uint8_t *ebuf = NULL;
    int64_t elen = 0, ecap = 0;

    struct pollfd pfds[3];
    pfds[0].fd = out_pipe[0]; pfds[0].events = POLLIN; pfds[0].revents = 0;
    pfds[1].fd = err_pipe[0]; pfds[1].events = POLLIN; pfds[1].revents = 0;
    nfds_t nfds = 2;
    if (cancel != NULL) {
        pfds[2].fd = cancel->pipe_rd; pfds[2].events = POLLIN; pfds[2].revents = 0;
        nfds = 3;
    }
    int open_cnt = 2;
    uint8_t chunk[4096];
    int64_t abort_err = 0;

    while (open_cnt > 0) {
        if (cancel != NULL && atomic_load_explicit(&cancel->cancelled, memory_order_acquire)) {
            abort_err = XY_IO_ERR_CANCELLED;
            break;
        }
        int poll_ms = -1;
        if (has_timeout) {
            int64_t rem_ns = deadline_ns - xy_monotonic_ns_raw();
            if (rem_ns <= 0) {
                abort_err = XY_IO_ERR_TIMED_OUT;
                break;
            }
            int64_t rem_ms = (rem_ns + 999999LL) / 1000000LL;
            poll_ms = (rem_ms > (int64_t)INT32_MAX) ? INT32_MAX : (int)rem_ms;
        }
        int pr = poll(pfds, nfds, poll_ms);
        if (pr < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (cancel != NULL &&
            ((pfds[2].revents & (POLLIN | POLLHUP | POLLERR)) ||
             atomic_load_explicit(&cancel->cancelled, memory_order_acquire))) {
            abort_err = XY_IO_ERR_CANCELLED;
            break;
        }
        if (pr == 0) {
            if (has_timeout && xy_monotonic_ns_raw() >= deadline_ns) {
                abort_err = XY_IO_ERR_TIMED_OUT;
                break;
            }
            continue;
        }
        for (int idx = 0; idx < 2; idx++) {
            if (pfds[idx].fd < 0) continue;
            if (pfds[idx].revents & (POLLIN | POLLHUP | POLLERR)) {
                ssize_t nr = read(pfds[idx].fd, chunk, sizeof(chunk));
                if (nr > 0) {
                    if (idx == 0) {
                        xylem_buf_append(&obuf, &olen, &ocap, chunk, (size_t)nr);
                    } else {
                        xylem_buf_append(&ebuf, &elen, &ecap, chunk, (size_t)nr);
                    }
                } else if (nr == 0 || (nr < 0 && errno != EINTR)) {
                    close(pfds[idx].fd);
                    pfds[idx].fd = -1;
                    open_cnt--;
                }
            }
        }
    }
    if (pfds[0].fd >= 0) close(pfds[0].fd);
    if (pfds[1].fd >= 0) close(pfds[1].fd);

    if (abort_err != 0) {
        close(exec_pipe[0]);
        xylem_free(obuf);
        xylem_free(ebuf);
        xy_process_kill_group_and_reap(pid);
        return abort_err;
    }

    int exec_errno = 0;
    ssize_t enr = read(exec_pipe[0], &exec_errno, sizeof(exec_errno));
    close(exec_pipe[0]);

    int status = 0;
    if (cancel != NULL || has_timeout) {
        for (;;) {
            pid_t w = waitpid(pid, &status, WNOHANG);
            if (w == pid) {
                break;
            }
            if (w < 0) {
                if (errno == EINTR) continue;
                break;
            }
            if (cancel != NULL && atomic_load_explicit(&cancel->cancelled, memory_order_acquire)) {
                abort_err = XY_IO_ERR_CANCELLED;
                break;
            }
            int wait_ms = 5;
            if (has_timeout) {
                int64_t rem_ns = deadline_ns - xy_monotonic_ns_raw();
                if (rem_ns <= 0) {
                    abort_err = XY_IO_ERR_TIMED_OUT;
                    break;
                }
                int64_t rem_ms = (rem_ns + 999999LL) / 1000000LL;
                if (rem_ms < wait_ms) wait_ms = (int)rem_ms;
            }
            if (cancel != NULL) {
                struct pollfd cpfd;
                cpfd.fd = cancel->pipe_rd;
                cpfd.events = POLLIN;
                cpfd.revents = 0;
                (void)poll(&cpfd, 1, wait_ms);
            } else {
                struct timespec ts;
                ts.tv_sec = 0;
                ts.tv_nsec = (long)wait_ms * 1000000L;
                nanosleep(&ts, NULL);
            }
        }
        if (abort_err != 0) {
            xylem_free(obuf);
            xylem_free(ebuf);
            xy_process_kill_group_and_reap(pid);
            return abort_err;
        }
    } else {
        while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    }

    if (enr == (ssize_t)sizeof(exec_errno) && exec_errno != 0) {
        xylem_free(obuf);
        xylem_free(ebuf);
        return (int64_t)exec_errno;
    }

    int64_t bad_o = (olen > 0) ? xylem_utf8_validate(obuf, olen) : -1;
    if (bad_o >= 0) {
        xylem_free(obuf);
        xylem_free(ebuf);
        return (bad_o == INT64_MAX) ? INT64_MIN : -(bad_o + 1);
    }
    int64_t bad_e = (elen > 0) ? xylem_utf8_validate(ebuf, elen) : -1;
    if (bad_e >= 0) {
        xylem_free(obuf);
        xylem_free(ebuf);
        return (bad_e == INT64_MAX) ? INT64_MIN : -(bad_e + 1);
    }

    *out_stdout = xylem_str_from_lit(obuf ? obuf : (const uint8_t *)"", olen);
    *out_stderr = xylem_str_from_lit(ebuf ? ebuf : (const uint8_t *)"", elen);
    xylem_free(obuf);
    xylem_free(ebuf);

    if (WIFEXITED(status)) {
        *out_code = (int64_t)WEXITSTATUS(status);
    } else if (WIFSIGNALED(status)) {
        *out_code = (int64_t)(128 + WTERMSIG(status));
    } else {
        *out_code = 1;
    }
    return 0;
}

int64_t xylem_process_run(
    const XyString *prog,
    const XyArray *args,
    int64_t *out_code,
    XyString **out_stdout,
    XyString **out_stderr) {
    return xy_process_run_impl(prog, args, NULL, false, 0, out_code, out_stdout, out_stderr);
}

int64_t xylem_process_run_cancel(
    const XyString *prog,
    const XyArray *args,
    uint64_t cancel_h,
    int64_t timeout_ms,
    int64_t *out_code,
    XyString **out_stdout,
    XyString **out_stderr) {
    XyCancel *c = (XyCancel *)(uintptr_t)cancel_h;
    return xy_process_run_impl(prog, args, c, timeout_ms >= 0, timeout_ms, out_code, out_stdout, out_stderr);
}

int64_t xylem_process_run_bytes(
    const XyString *prog,
    const XyArray *args,
    const XyString *cwd,
    const XyArray *extra_env,
    const XyArray *stdin_bytes,
    uint64_t cancel_h,
    int64_t timeout_ms,
    int64_t *out_code,
    XyArray **out_stdout,
    XyArray **out_stderr) {
    pthread_once(&g_xy_sigpipe_once, xy_ignore_sigpipe_init);
    *out_code = 0;
    *out_stdout = NULL;
    *out_stderr = NULL;
    XyCancel *cancel = (XyCancel *)(uintptr_t)cancel_h;
    bool has_timeout = (timeout_ms >= 0);
    if (cancel != NULL && atomic_load_explicit(&cancel->cancelled, memory_order_acquire)) {
        return XY_IO_ERR_CANCELLED;
    }
    if (has_timeout && timeout_ms <= 0) {
        return XY_IO_ERR_TIMED_OUT;
    }
    if (prog->len == 0 || memchr(prog->data, '\0', (size_t)prog->len) != NULL) {
        return (int64_t)EINVAL;
    }
    if (cwd != NULL && cwd->len > 0 && memchr(cwd->data, '\0', (size_t)cwd->len) != NULL) {
        return (int64_t)EINVAL;
    }
    XyString **arg_elems = (XyString **)args->data;
    for (int64_t i = 0; i < args->len; i++) {
        if (arg_elems[i]->len > 0 && memchr(arg_elems[i]->data, '\0', (size_t)arg_elems[i]->len) != NULL) {
            return (int64_t)EINVAL;
        }
    }

    char **c_envp = NULL;
    char **owned_env = NULL;
    int64_t owned_env_cnt = 0;
    int64_t env_rc = xy_build_envp(extra_env, &c_envp, &owned_env, &owned_env_cnt);
    if (env_rc != 0) {
        return env_rc;
    }

    int64_t deadline_ns = has_timeout ? xy_deadline_ns_from_ms(timeout_ms) : 0;

    int in_pipe[2] = {-1, -1};
    int out_pipe[2] = {-1, -1};
    int err_pipe[2] = {-1, -1};
    int exec_pipe[2] = {-1, -1};
    if (pipe(in_pipe) != 0) {
        int e = errno;
        xy_free_envp(c_envp, owned_env, owned_env_cnt);
        return (e > 0) ? (int64_t)e : 1;
    }
    if (pipe(out_pipe) != 0) {
        int e = errno;
        close(in_pipe[0]); close(in_pipe[1]);
        xy_free_envp(c_envp, owned_env, owned_env_cnt);
        return (e > 0) ? (int64_t)e : 1;
    }
    if (pipe(err_pipe) != 0) {
        int e = errno;
        close(in_pipe[0]); close(in_pipe[1]);
        close(out_pipe[0]); close(out_pipe[1]);
        xy_free_envp(c_envp, owned_env, owned_env_cnt);
        return (e > 0) ? (int64_t)e : 1;
    }
    if (pipe(exec_pipe) != 0) {
        int e = errno;
        close(in_pipe[0]); close(in_pipe[1]);
        close(out_pipe[0]); close(out_pipe[1]);
        close(err_pipe[0]); close(err_pipe[1]);
        xy_free_envp(c_envp, owned_env, owned_env_cnt);
        return (e > 0) ? (int64_t)e : 1;
    }
    xy_set_cloexec(in_pipe[0]);   xy_set_cloexec(in_pipe[1]);
    xy_set_cloexec(out_pipe[0]);  xy_set_cloexec(out_pipe[1]);
    xy_set_cloexec(err_pipe[0]);  xy_set_cloexec(err_pipe[1]);
    xy_set_cloexec(exec_pipe[0]); xy_set_cloexec(exec_pipe[1]);

    int64_t argv_slots = xylem_checked_add_i64(args->len, 2, "process argv overflow");
    char **c_argv = (char **)xylem_alloc(xylem_checked_mul_i64(argv_slots, (int64_t)sizeof(char *), "process argv overflow"));
    c_argv[0] = (char *)prog->data;
    for (int64_t i = 0; i < args->len; i++) {
        c_argv[i + 1] = (char *)arg_elems[i]->data;
    }
    c_argv[args->len + 1] = NULL;
    const char *c_cwd = (cwd != NULL && cwd->len > 0) ? (const char *)cwd->data : NULL;

    pid_t pid = fork();
    if (pid < 0) {
        int e = errno;
        xylem_free(c_argv);
        xy_free_envp(c_envp, owned_env, owned_env_cnt);
        close(in_pipe[0]); close(in_pipe[1]);
        close(out_pipe[0]); close(out_pipe[1]);
        close(err_pipe[0]); close(err_pipe[1]);
        close(exec_pipe[0]); close(exec_pipe[1]);
        return (e > 0) ? (int64_t)e : 1;
    }
    if (pid == 0) {
        (void)setpgid(0, 0);
        (void)signal(SIGPIPE, SIG_DFL);
        close(in_pipe[1]);
        close(out_pipe[0]);
        close(err_pipe[0]);
        close(exec_pipe[0]);
        xy_dup2_keep_open(in_pipe[0], STDIN_FILENO);
        xy_dup2_keep_open(out_pipe[1], STDOUT_FILENO);
        xy_dup2_keep_open(err_pipe[1], STDERR_FILENO);
        if (in_pipe[0] != STDIN_FILENO) close(in_pipe[0]);
        if (out_pipe[1] != STDOUT_FILENO) close(out_pipe[1]);
        if (err_pipe[1] != STDERR_FILENO) close(err_pipe[1]);
        if (c_cwd != NULL && chdir(c_cwd) != 0) {
            int e = (errno > 0) ? errno : ENOENT;
            (void)write(exec_pipe[1], &e, sizeof(e));
            close(exec_pipe[1]);
            _exit(127);
        }
        if (c_envp != NULL) {
            xy_get_environ() = c_envp;
        }
        execvp(c_argv[0], c_argv);
        int e = (errno > 0) ? errno : ENOENT;
        (void)write(exec_pipe[1], &e, sizeof(e));
        close(exec_pipe[1]);
        _exit(127);
    }

    (void)setpgid(pid, pid);
    xylem_free(c_argv);
    xy_free_envp(c_envp, owned_env, owned_env_cnt);
    close(in_pipe[0]);
    close(out_pipe[1]);
    close(err_pipe[1]);
    close(exec_pipe[1]);

    xy_set_nonblock(in_pipe[1]);
    xy_set_nonblock(out_pipe[0]);
    xy_set_nonblock(err_pipe[0]);

    int64_t in_len = (stdin_bytes != NULL) ? stdin_bytes->len : 0;
    const uint8_t *in_data = (stdin_bytes != NULL) ? (const uint8_t *)stdin_bytes->data : NULL;
    int64_t in_off = 0;
    if (in_len <= 0) {
        close(in_pipe[1]);
        in_pipe[1] = -1;
    }

    uint8_t *obuf = NULL;
    int64_t olen = 0, ocap = 0;
    uint8_t *ebuf = NULL;
    int64_t elen = 0, ecap = 0;

    struct pollfd pfds[4];
    pfds[0].fd = out_pipe[0]; pfds[0].events = POLLIN;  pfds[0].revents = 0;
    pfds[1].fd = err_pipe[0]; pfds[1].events = POLLIN;  pfds[1].revents = 0;
    pfds[2].fd = in_pipe[1];  pfds[2].events = POLLOUT; pfds[2].revents = 0;
    nfds_t nfds = 3;
    if (cancel != NULL) {
        pfds[3].fd = cancel->pipe_rd; pfds[3].events = POLLIN; pfds[3].revents = 0;
        nfds = 4;
    }
    int open_cnt = 2;
    uint8_t chunk[4096];
    int64_t abort_err = 0;

    while (open_cnt > 0) {
        if (cancel != NULL && atomic_load_explicit(&cancel->cancelled, memory_order_acquire)) {
            abort_err = XY_IO_ERR_CANCELLED;
            break;
        }
        int poll_ms = -1;
        if (has_timeout) {
            int64_t rem_ns = deadline_ns - xy_monotonic_ns_raw();
            if (rem_ns <= 0) {
                abort_err = XY_IO_ERR_TIMED_OUT;
                break;
            }
            int64_t rem_ms = (rem_ns + 999999LL) / 1000000LL;
            poll_ms = (rem_ms > (int64_t)INT32_MAX) ? INT32_MAX : (int)rem_ms;
        }
        int pr = poll(pfds, nfds, poll_ms);
        if (pr < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (cancel != NULL &&
            ((pfds[3].revents & (POLLIN | POLLHUP | POLLERR)) ||
             atomic_load_explicit(&cancel->cancelled, memory_order_acquire))) {
            abort_err = XY_IO_ERR_CANCELLED;
            break;
        }
        if (pr == 0) {
            if (has_timeout && xy_monotonic_ns_raw() >= deadline_ns) {
                abort_err = XY_IO_ERR_TIMED_OUT;
                break;
            }
            continue;
        }
        if (pfds[2].fd >= 0 && (pfds[2].revents & (POLLOUT | POLLERR | POLLHUP))) {
            int64_t rem_in = in_len - in_off;
            size_t to_write = (rem_in > 4096) ? 4096 : (size_t)rem_in;
            ssize_t nw = write(pfds[2].fd, in_data + in_off, to_write);
            if (nw > 0) {
                in_off += (int64_t)nw;
                if (in_off >= in_len) {
                    close(pfds[2].fd);
                    pfds[2].fd = -1;
                }
            } else if (nw < 0 && (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR)) {
                /* Retry next poll */
            } else {
                close(pfds[2].fd);
                pfds[2].fd = -1;
            }
        }
        for (int idx = 0; idx < 2; idx++) {
            if (pfds[idx].fd < 0) continue;
            if (pfds[idx].revents & (POLLIN | POLLHUP | POLLERR)) {
                ssize_t nr = read(pfds[idx].fd, chunk, sizeof(chunk));
                if (nr > 0) {
                    if (idx == 0) {
                        xylem_buf_append(&obuf, &olen, &ocap, chunk, (size_t)nr);
                    } else {
                        xylem_buf_append(&ebuf, &elen, &ecap, chunk, (size_t)nr);
                    }
                } else if (nr < 0 && (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR)) {
                    /* Retry next poll */
                } else {
                    close(pfds[idx].fd);
                    pfds[idx].fd = -1;
                    open_cnt--;
                }
            }
        }
    }
    if (pfds[0].fd >= 0) close(pfds[0].fd);
    if (pfds[1].fd >= 0) close(pfds[1].fd);
    if (pfds[2].fd >= 0) close(pfds[2].fd);

    if (abort_err != 0) {
        close(exec_pipe[0]);
        xylem_free(obuf);
        xylem_free(ebuf);
        (void)xy_process_kill_group_and_reap(pid);
        return abort_err;
    }

    int exec_errno = 0;
    ssize_t enr = read(exec_pipe[0], &exec_errno, sizeof(exec_errno));
    close(exec_pipe[0]);

    int status = 0;
    if (cancel != NULL || has_timeout) {
        for (;;) {
            pid_t w = waitpid(pid, &status, WNOHANG);
            if (w == pid) break;
            if (w < 0) {
                if (errno == EINTR) continue;
                break;
            }
            if (cancel != NULL && atomic_load_explicit(&cancel->cancelled, memory_order_acquire)) {
                abort_err = XY_IO_ERR_CANCELLED;
                break;
            }
            int wait_ms = 5;
            if (has_timeout) {
                int64_t rem_ns = deadline_ns - xy_monotonic_ns_raw();
                if (rem_ns <= 0) {
                    abort_err = XY_IO_ERR_TIMED_OUT;
                    break;
                }
                int64_t rem_ms = (rem_ns + 999999LL) / 1000000LL;
                if (rem_ms < wait_ms) wait_ms = (int)rem_ms;
            }
            if (cancel != NULL) {
                struct pollfd cpfd;
                cpfd.fd = cancel->pipe_rd;
                cpfd.events = POLLIN;
                cpfd.revents = 0;
                (void)poll(&cpfd, 1, wait_ms);
            } else {
                struct timespec ts;
                ts.tv_sec = 0;
                ts.tv_nsec = (long)wait_ms * 1000000L;
                nanosleep(&ts, NULL);
            }
        }
        if (abort_err != 0) {
            xylem_free(obuf);
            xylem_free(ebuf);
            (void)xy_process_kill_group_and_reap(pid);
            return abort_err;
        }
    } else {
        while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    }

    if (enr == (ssize_t)sizeof(exec_errno) && exec_errno != 0) {
        xylem_free(obuf);
        xylem_free(ebuf);
        return (int64_t)exec_errno;
    }

    XyArray *out_arr = xylem_arr_new(1, olen);
    if (olen > 0) {
        memcpy(out_arr->data, obuf, (size_t)olen);
        out_arr->len = olen;
    }
    XyArray *err_arr = xylem_arr_new(1, elen);
    if (elen > 0) {
        memcpy(err_arr->data, ebuf, (size_t)elen);
        err_arr->len = elen;
    }
    xylem_free(obuf);
    xylem_free(ebuf);
    *out_stdout = out_arr;
    *out_stderr = err_arr;
    *out_code = xy_status_to_exit_code(status);
    return 0;
}

typedef struct {
    pid_t pid;
    int stdin_fd;
    int stdout_fd;
    int stderr_fd;
    bool reaped;
    int64_t exit_code;
    pthread_mutex_t stdin_mu;
    pthread_mutex_t stdout_mu;
    pthread_mutex_t stderr_mu;
    pthread_mutex_t state_mu;
} XyChild;

uint64_t xylem_process_spawn(
    const XyString *prog,
    const XyArray *args,
    const XyString *cwd,
    const XyArray *extra_env,
    int64_t *out_err) {
    pthread_once(&g_xy_sigpipe_once, xy_ignore_sigpipe_init);
    *out_err = 0;
    if (prog->len == 0 || memchr(prog->data, '\0', (size_t)prog->len) != NULL) {
        *out_err = (int64_t)EINVAL;
        return 0;
    }
    if (cwd != NULL && cwd->len > 0 && memchr(cwd->data, '\0', (size_t)cwd->len) != NULL) {
        *out_err = (int64_t)EINVAL;
        return 0;
    }
    XyString **arg_elems = (XyString **)args->data;
    for (int64_t i = 0; i < args->len; i++) {
        if (arg_elems[i]->len > 0 && memchr(arg_elems[i]->data, '\0', (size_t)arg_elems[i]->len) != NULL) {
            *out_err = (int64_t)EINVAL;
            return 0;
        }
    }

    char **c_envp = NULL;
    char **owned_env = NULL;
    int64_t owned_env_cnt = 0;
    int64_t env_rc = xy_build_envp(extra_env, &c_envp, &owned_env, &owned_env_cnt);
    if (env_rc != 0) {
        *out_err = env_rc;
        return 0;
    }

    int in_pipe[2] = {-1, -1};
    int out_pipe[2] = {-1, -1};
    int err_pipe[2] = {-1, -1};
    int exec_pipe[2] = {-1, -1};
    if (pipe(in_pipe) != 0) {
        int e = errno;
        xy_free_envp(c_envp, owned_env, owned_env_cnt);
        *out_err = (e > 0) ? (int64_t)e : 1;
        return 0;
    }
    if (pipe(out_pipe) != 0) {
        int e = errno;
        close(in_pipe[0]); close(in_pipe[1]);
        xy_free_envp(c_envp, owned_env, owned_env_cnt);
        *out_err = (e > 0) ? (int64_t)e : 1;
        return 0;
    }
    if (pipe(err_pipe) != 0) {
        int e = errno;
        close(in_pipe[0]); close(in_pipe[1]);
        close(out_pipe[0]); close(out_pipe[1]);
        xy_free_envp(c_envp, owned_env, owned_env_cnt);
        *out_err = (e > 0) ? (int64_t)e : 1;
        return 0;
    }
    if (pipe(exec_pipe) != 0) {
        int e = errno;
        close(in_pipe[0]); close(in_pipe[1]);
        close(out_pipe[0]); close(out_pipe[1]);
        close(err_pipe[0]); close(err_pipe[1]);
        xy_free_envp(c_envp, owned_env, owned_env_cnt);
        *out_err = (e > 0) ? (int64_t)e : 1;
        return 0;
    }
    xy_set_cloexec(in_pipe[0]);   xy_set_cloexec(in_pipe[1]);
    xy_set_cloexec(out_pipe[0]);  xy_set_cloexec(out_pipe[1]);
    xy_set_cloexec(err_pipe[0]);  xy_set_cloexec(err_pipe[1]);
    xy_set_cloexec(exec_pipe[0]); xy_set_cloexec(exec_pipe[1]);

    int64_t argv_slots = xylem_checked_add_i64(args->len, 2, "process argv overflow");
    char **c_argv = (char **)xylem_alloc(xylem_checked_mul_i64(argv_slots, (int64_t)sizeof(char *), "process argv overflow"));
    c_argv[0] = (char *)prog->data;
    for (int64_t i = 0; i < args->len; i++) {
        c_argv[i + 1] = (char *)arg_elems[i]->data;
    }
    c_argv[args->len + 1] = NULL;
    const char *c_cwd = (cwd != NULL && cwd->len > 0) ? (const char *)cwd->data : NULL;

    pid_t pid = fork();
    if (pid < 0) {
        int e = errno;
        xylem_free(c_argv);
        xy_free_envp(c_envp, owned_env, owned_env_cnt);
        close(in_pipe[0]); close(in_pipe[1]);
        close(out_pipe[0]); close(out_pipe[1]);
        close(err_pipe[0]); close(err_pipe[1]);
        close(exec_pipe[0]); close(exec_pipe[1]);
        *out_err = (e > 0) ? (int64_t)e : 1;
        return 0;
    }
    if (pid == 0) {
        (void)setpgid(0, 0);
        (void)signal(SIGPIPE, SIG_DFL);
        close(in_pipe[1]);
        close(out_pipe[0]);
        close(err_pipe[0]);
        close(exec_pipe[0]);
        xy_dup2_keep_open(in_pipe[0], STDIN_FILENO);
        xy_dup2_keep_open(out_pipe[1], STDOUT_FILENO);
        xy_dup2_keep_open(err_pipe[1], STDERR_FILENO);
        if (in_pipe[0] != STDIN_FILENO) close(in_pipe[0]);
        if (out_pipe[1] != STDOUT_FILENO) close(out_pipe[1]);
        if (err_pipe[1] != STDERR_FILENO) close(err_pipe[1]);
        if (c_cwd != NULL && chdir(c_cwd) != 0) {
            int e = (errno > 0) ? errno : ENOENT;
            (void)write(exec_pipe[1], &e, sizeof(e));
            close(exec_pipe[1]);
            _exit(127);
        }
        if (c_envp != NULL) {
            xy_get_environ() = c_envp;
        }
        execvp(c_argv[0], c_argv);
        int e = (errno > 0) ? errno : ENOENT;
        (void)write(exec_pipe[1], &e, sizeof(e));
        close(exec_pipe[1]);
        _exit(127);
    }

    (void)setpgid(pid, pid);
    xylem_free(c_argv);
    xy_free_envp(c_envp, owned_env, owned_env_cnt);
    close(in_pipe[0]);
    close(out_pipe[1]);
    close(err_pipe[1]);
    close(exec_pipe[1]);

    int exec_errno = 0;
    ssize_t enr = 0;
    while ((enr = read(exec_pipe[0], &exec_errno, sizeof(exec_errno))) < 0 && errno == EINTR) {}
    close(exec_pipe[0]);
    if (enr == (ssize_t)sizeof(exec_errno) && exec_errno != 0) {
        close(in_pipe[1]);
        close(out_pipe[0]);
        close(err_pipe[0]);
        int st = 0;
        while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
        *out_err = (int64_t)exec_errno;
        return 0;
    }

    xy_set_nonblock(out_pipe[0]);
    xy_set_nonblock(err_pipe[0]);

    XyChild *ch = (XyChild *)xylem_alloc((int64_t)sizeof(XyChild));
    ch->pid = pid;
    ch->stdin_fd = in_pipe[1];
    ch->stdout_fd = out_pipe[0];
    ch->stderr_fd = err_pipe[0];
    ch->reaped = false;
    ch->exit_code = 0;
    pthread_mutex_init(&ch->stdin_mu, NULL);
    pthread_mutex_init(&ch->stdout_mu, NULL);
    pthread_mutex_init(&ch->stderr_mu, NULL);
    pthread_mutex_init(&ch->state_mu, NULL);
    atomic_fetch_add_explicit(&g_live_sync_objs, 1, memory_order_relaxed);
    return (uint64_t)(uintptr_t)ch;
}

int64_t xylem_process_write_stdin(uint64_t child_h, const XyArray *bytes, int64_t *out_written) {
    XyChild *ch = (XyChild *)(uintptr_t)child_h;
    *out_written = 0;
    pthread_mutex_lock(&ch->stdin_mu);
    if (ch->stdin_fd < 0) {
        pthread_mutex_unlock(&ch->stdin_mu);
        return (int64_t)EPIPE;
    }
    const uint8_t *src = (const uint8_t *)bytes->data;
    int64_t total = bytes->len;
    int64_t off = 0;
    while (off < total) {
        ssize_t nw = write(ch->stdin_fd, src + off, (size_t)(total - off));
        if (nw > 0) {
            off += (int64_t)nw;
        } else if (nw < 0 && errno == EINTR) {
            continue;
        } else {
            int e = (errno > 0) ? errno : EPIPE;
            pthread_mutex_unlock(&ch->stdin_mu);
            *out_written = off;
            return (int64_t)e;
        }
    }
    pthread_mutex_unlock(&ch->stdin_mu);
    *out_written = off;
    return 0;
}

void xylem_process_close_stdin(uint64_t child_h) {
    XyChild *ch = (XyChild *)(uintptr_t)child_h;
    pthread_mutex_lock(&ch->stdin_mu);
    if (ch->stdin_fd >= 0) {
        close(ch->stdin_fd);
        ch->stdin_fd = -1;
    }
    pthread_mutex_unlock(&ch->stdin_mu);
}

static XyArray *xy_process_read_pipe(
    int *fd_ptr,
    pthread_mutex_t *mu,
    int64_t max_bytes,
    uint64_t cancel_h,
    int64_t timeout_ms,
    int64_t *out_err) {
    *out_err = 0;
    if (max_bytes < 0) {
        *out_err = (int64_t)EINVAL;
        return NULL;
    }
    XyCancel *cancel = (XyCancel *)(uintptr_t)cancel_h;
    bool has_timeout = (timeout_ms >= 0);
    if (cancel != NULL && atomic_load_explicit(&cancel->cancelled, memory_order_acquire)) {
        *out_err = XY_IO_ERR_CANCELLED;
        return NULL;
    }
    if (max_bytes == 0) {
        return xylem_arr_new(1, 0);
    }
    int64_t deadline_ns = has_timeout ? xy_deadline_ns_from_ms(timeout_ms) : 0;

    pthread_mutex_lock(mu);
    if (*fd_ptr < 0) {
        pthread_mutex_unlock(mu);
        return xylem_arr_new(1, 0);
    }

    XyArray *arr = xylem_arr_new(1, max_bytes);
    for (;;) {
        if (cancel != NULL && atomic_load_explicit(&cancel->cancelled, memory_order_acquire)) {
            pthread_mutex_unlock(mu);
            xylem_arr_free(arr);
            *out_err = XY_IO_ERR_CANCELLED;
            return NULL;
        }
        ssize_t nr = read(*fd_ptr, arr->data, (size_t)max_bytes);
        if (nr > 0) {
            arr->len = (int64_t)nr;
            pthread_mutex_unlock(mu);
            return arr;
        }
        if (nr == 0) {
            close(*fd_ptr);
            *fd_ptr = -1;
            pthread_mutex_unlock(mu);
            return arr; /* len == 0 -> EOF */
        }
        if (errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR) {
            int e = errno;
            pthread_mutex_unlock(mu);
            xylem_arr_free(arr);
            *out_err = (e > 0) ? (int64_t)e : 1;
            return NULL;
        }
        int poll_ms = -1;
        if (has_timeout) {
            int64_t rem_ns = deadline_ns - xy_monotonic_ns_raw();
            if (rem_ns <= 0) {
                pthread_mutex_unlock(mu);
                xylem_arr_free(arr);
                *out_err = XY_IO_ERR_TIMED_OUT;
                return NULL;
            }
            int64_t rem_ms = (rem_ns + 999999LL) / 1000000LL;
            poll_ms = (rem_ms > (int64_t)INT32_MAX) ? INT32_MAX : (int)rem_ms;
        }
        struct pollfd pfds[2];
        pfds[0].fd = *fd_ptr; pfds[0].events = POLLIN; pfds[0].revents = 0;
        nfds_t nfds = 1;
        if (cancel != NULL) {
            pfds[1].fd = cancel->pipe_rd; pfds[1].events = POLLIN; pfds[1].revents = 0;
            nfds = 2;
        }
        int pr = poll(pfds, nfds, poll_ms);
        if (pr < 0) {
            if (errno == EINTR) continue;
            int e = errno;
            pthread_mutex_unlock(mu);
            xylem_arr_free(arr);
            *out_err = (e > 0) ? (int64_t)e : 1;
            return NULL;
        }
        if (cancel != NULL &&
            ((pfds[1].revents & (POLLIN | POLLHUP | POLLERR)) ||
             atomic_load_explicit(&cancel->cancelled, memory_order_acquire))) {
            pthread_mutex_unlock(mu);
            xylem_arr_free(arr);
            *out_err = XY_IO_ERR_CANCELLED;
            return NULL;
        }
        if (pr == 0 && has_timeout && xy_monotonic_ns_raw() >= deadline_ns) {
            pthread_mutex_unlock(mu);
            xylem_arr_free(arr);
            *out_err = XY_IO_ERR_TIMED_OUT;
            return NULL;
        }
    }
}

XyArray *xylem_process_read_stdout(uint64_t child_h, int64_t max_bytes, uint64_t cancel_h, int64_t timeout_ms, int64_t *out_err) {
    XyChild *ch = (XyChild *)(uintptr_t)child_h;
    return xy_process_read_pipe(&ch->stdout_fd, &ch->stdout_mu, max_bytes, cancel_h, timeout_ms, out_err);
}

XyArray *xylem_process_read_stderr(uint64_t child_h, int64_t max_bytes, uint64_t cancel_h, int64_t timeout_ms, int64_t *out_err) {
    XyChild *ch = (XyChild *)(uintptr_t)child_h;
    return xy_process_read_pipe(&ch->stderr_fd, &ch->stderr_mu, max_bytes, cancel_h, timeout_ms, out_err);
}

int64_t xylem_process_kill(uint64_t child_h) {
    XyChild *ch = (XyChild *)(uintptr_t)child_h;
    pthread_mutex_lock(&ch->state_mu);
    if (!ch->reaped) {
        if (kill(-ch->pid, SIGKILL) != 0 && errno != ESRCH) {
            int e = errno;
            pthread_mutex_unlock(&ch->state_mu);
            return (e > 0) ? (int64_t)e : 1;
        }
    }
    pthread_mutex_unlock(&ch->state_mu);
    return 0;
}

int64_t xylem_process_wait_cancel(uint64_t child_h, uint64_t cancel_h, int64_t timeout_ms, int64_t *out_code) {
    XyChild *ch = (XyChild *)(uintptr_t)child_h;
    XyCancel *cancel = (XyCancel *)(uintptr_t)cancel_h;
    bool has_timeout = (timeout_ms >= 0);
    *out_code = 0;
    int64_t deadline_ns = has_timeout ? xy_deadline_ns_from_ms(timeout_ms) : 0;

    for (;;) {
        int status = 0;
        pthread_mutex_lock(&ch->state_mu);
        if (ch->reaped) {
            *out_code = ch->exit_code;
            pthread_mutex_unlock(&ch->state_mu);
            return 0;
        }
        pid_t w = waitpid(ch->pid, &status, WNOHANG);
        if (w == ch->pid) {
            ch->exit_code = xy_status_to_exit_code(status);
            ch->reaped = true;
            *out_code = ch->exit_code;
            pthread_mutex_unlock(&ch->state_mu);
            return 0;
        }
        if (w < 0 && errno == ECHILD) {
            ch->reaped = true;
            ch->exit_code = 0;
            *out_code = 0;
            pthread_mutex_unlock(&ch->state_mu);
            return 0;
        }
        pthread_mutex_unlock(&ch->state_mu);

        if (cancel != NULL && atomic_load_explicit(&cancel->cancelled, memory_order_acquire)) {
            return XY_IO_ERR_CANCELLED;
        }
        int wait_ms = 5;
        if (has_timeout) {
            int64_t rem_ns = deadline_ns - xy_monotonic_ns_raw();
            if (rem_ns <= 0) {
                return XY_IO_ERR_TIMED_OUT;
            }
            int64_t rem_ms = (rem_ns + 999999LL) / 1000000LL;
            if (rem_ms < wait_ms) wait_ms = (int)rem_ms;
        }
        if (cancel != NULL) {
            struct pollfd cpfd;
            cpfd.fd = cancel->pipe_rd;
            cpfd.events = POLLIN;
            cpfd.revents = 0;
            (void)poll(&cpfd, 1, wait_ms);
        } else {
            struct timespec ts;
            ts.tv_sec = 0;
            ts.tv_nsec = (long)wait_ms * 1000000L;
            nanosleep(&ts, NULL);
        }
    }
}

int64_t xylem_process_close(uint64_t child_h) {
    XyChild *ch = (XyChild *)(uintptr_t)child_h;
    if (ch->stdin_fd >= 0) { close(ch->stdin_fd); ch->stdin_fd = -1; }
    if (ch->stdout_fd >= 0) { close(ch->stdout_fd); ch->stdout_fd = -1; }
    if (ch->stderr_fd >= 0) { close(ch->stderr_fd); ch->stderr_fd = -1; }
    int64_t code = ch->exit_code;
    if (!ch->reaped) {
        int status = 0;
        pid_t w = waitpid(ch->pid, &status, WNOHANG);
        if (w == ch->pid) {
            code = xy_status_to_exit_code(status);
        } else if (w == 0) {
            code = xy_process_kill_group_and_reap(ch->pid);
        }
        ch->reaped = true;
        ch->exit_code = code;
    }
    pthread_mutex_destroy(&ch->stdin_mu);
    pthread_mutex_destroy(&ch->stdout_mu);
    pthread_mutex_destroy(&ch->stderr_mu);
    pthread_mutex_destroy(&ch->state_mu);
    xylem_free(ch);
    atomic_fetch_sub_explicit(&g_live_sync_objs, 1, memory_order_acq_rel);
    return code;
}

int64_t xylem_time_now_ms(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) != 0) {
        return 0;
    }
    return (int64_t)ts.tv_sec * 1000LL + (int64_t)(ts.tv_nsec / 1000000LL);
}

int64_t xylem_time_monotonic_ms(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0;
    }
    return (int64_t)ts.tv_sec * 1000LL + (int64_t)(ts.tv_nsec / 1000000LL);
}

int64_t xylem_time_monotonic_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0;
    }
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

void xylem_time_sleep_ms(int64_t ms) {
    if (ms <= 0) {
        return;
    }
    struct timespec req;
    req.tv_sec = (time_t)(ms / 1000LL);
    req.tv_nsec = (long)((ms % 1000LL) * 1000000LL);
    struct timespec rem;
    while (nanosleep(&req, &rem) == -1 && errno == EINTR) {
        req = rem;
    }
}

/* ========================== Stage 9: Trap.catchPure, CrashSnapshot, File+, Signal, Os ========================== */

bool xylem_trap_catch_pure(
    void (*runner)(void *clo, void *arg_ptr, void *out_ptr),
    void *clo,
    void *arg_ptr,
    void *out_ptr,
    XyString **out_err) {
    XyTrapFrame frame;
    memset(&frame, 0, sizeof(frame));
    XyTrapFrame *volatile prev_frame = g_tls_trap_frame;
    frame.parent = prev_frame;
    g_tls_trap_frame = &frame;
    if (setjmp(frame.jb) == 0) {
        runner(clo, arg_ptr, out_ptr);
        g_tls_trap_frame = prev_frame;
        free(frame.ptrs);
        *out_err = NULL;
        return true;
    } else {
        g_tls_trap_frame = prev_frame;
        for (size_t i = 0; i < frame.cap; i++) {
            void *p = frame.ptrs[i];
            if (p != NULL && p != XY_TRAP_TOMBSTONE) {
                free(p);
                atomic_fetch_sub_explicit(&g_live_allocs, 1, memory_order_acq_rel);
            }
        }
        free(frame.ptrs);
        const char *m = frame.trap_msg ? frame.trap_msg : "runtime trap";
        *out_err = xylem_str_from_lit((const uint8_t *)m, (int64_t)strlen(m));
        return false;
    }
}

uint64_t xylem_crash_snap_open(const XyString *path, int64_t *out_err) {
    if (path->len == 0 || memchr(path->data, '\0', (size_t)path->len) != NULL) {
        *out_err = (int64_t)EINVAL;
        return 0;
    }
    XyCrashSnapshot *snap = (XyCrashSnapshot *)xylem_alloc((int64_t)sizeof(XyCrashSnapshot));
    pthread_mutex_init(&snap->commit_mu, NULL);
    int64_t plen = xylem_checked_add_i64(path->len, 1, "snapshot path overflow");
    int64_t tlen = xylem_checked_add_i64(path->len, 5, "snapshot tmp path overflow");
    snap->path = (char *)xylem_alloc(plen);
    snap->tmp_path = (char *)xylem_alloc(tlen);
    memcpy(snap->path, path->data, (size_t)path->len);
    snap->path[path->len] = '\0';
    memcpy(snap->tmp_path, path->data, (size_t)path->len);
    memcpy(snap->tmp_path + path->len, ".tmp", 5);
    snap->buf[0] = NULL; snap->buf[1] = NULL;
    snap->len[0] = 0;    snap->len[1] = 0;
    snap->cap[0] = 0;    snap->cap[1] = 0;
    atomic_init(&snap->active_idx, -1);

    int slot = -1;
    for (int i = 0; i < XY_CRASH_SNAP_SLOTS; i++) {
        XyCrashSnapshot *expected = NULL;
        if (atomic_compare_exchange_strong_explicit(
                &g_crash_snapshots[i], &expected, snap, memory_order_acq_rel, memory_order_acquire)) {
            slot = i;
            break;
        }
    }
    if (slot < 0) {
        pthread_mutex_destroy(&snap->commit_mu);
        xylem_free(snap->path);
        xylem_free(snap->tmp_path);
        xylem_free(snap);
        *out_err = (int64_t)ENOSPC;
        return 0;
    }
    atomic_fetch_add_explicit(&g_live_sync_objs, 1, memory_order_relaxed);
    *out_err = 0;
    return (uint64_t)(uintptr_t)snap;
}

void xylem_crash_snap_commit(uint64_t h, const XyArray *bytes) {
    XyCrashSnapshot *snap = (XyCrashSnapshot *)(uintptr_t)h;
    pthread_mutex_lock(&snap->commit_mu);
    int cur = atomic_load_explicit(&snap->active_idx, memory_order_relaxed);
    int dst = (cur == 0) ? 1 : 0;
    size_t need = (bytes->len > 0) ? (size_t)bytes->len : 0;
    if (need > snap->cap[dst]) {
        uint8_t *nb = (uint8_t *)xylem_alloc((int64_t)need);
        xylem_free(snap->buf[dst]);
        snap->buf[dst] = nb;
        snap->cap[dst] = need;
    }
    if (need > 0) {
        memcpy(snap->buf[dst], bytes->data, need);
    }
    snap->len[dst] = need;
    atomic_store_explicit(&snap->active_idx, dst, memory_order_release);
    pthread_mutex_unlock(&snap->commit_mu);
}

void xylem_crash_snap_close(uint64_t h) {
    XyCrashSnapshot *snap = (XyCrashSnapshot *)(uintptr_t)h;
    for (int i = 0; i < XY_CRASH_SNAP_SLOTS; i++) {
        XyCrashSnapshot *expected = snap;
        if (atomic_compare_exchange_strong_explicit(
                &g_crash_snapshots[i], &expected, NULL, memory_order_acq_rel, memory_order_acquire)) {
            break;
        }
    }
    pthread_mutex_destroy(&snap->commit_mu);
    xylem_free(snap->buf[0]);
    xylem_free(snap->buf[1]);
    xylem_free(snap->path);
    xylem_free(snap->tmp_path);
    xylem_free(snap);
    atomic_fetch_sub_explicit(&g_live_sync_objs, 1, memory_order_acq_rel);
}

int64_t xylem_file_rename(const XyString *old_path, const XyString *new_path) {
    if (old_path->len == 0 || new_path->len == 0 ||
        memchr(old_path->data, '\0', (size_t)old_path->len) != NULL ||
        memchr(new_path->data, '\0', (size_t)new_path->len) != NULL) {
        return (int64_t)EINVAL;
    }
    errno = 0;
    if (rename((const char *)old_path->data, (const char *)new_path->data) != 0) {
        return (errno > 0) ? (int64_t)errno : 1;
    }
    return 0;
}

int64_t xylem_file_sync(void *fp_raw) {
    FILE *fp = (FILE *)fp_raw;
    errno = 0;
    if (fflush(fp) != 0) {
        return (errno > 0) ? (int64_t)errno : 1;
    }
    errno = 0;
    if (fsync(fileno(fp)) != 0) {
        return (errno > 0) ? (int64_t)errno : 1;
    }
    return 0;
}

int64_t xylem_file_size(const XyString *path, int64_t *out_size) {
    *out_size = 0;
    if (path->len == 0 || memchr(path->data, '\0', (size_t)path->len) != NULL) {
        return (int64_t)EINVAL;
    }
    struct stat st;
    errno = 0;
    if (stat((const char *)path->data, &st) != 0) {
        return (errno > 0) ? (int64_t)errno : 1;
    }
    *out_size = (int64_t)st.st_size;
    return 0;
}

XyArray *xylem_file_read_chunk(void *fp_raw, int64_t max_bytes, int64_t *out_err) {
    if (max_bytes < 0) {
        *out_err = (int64_t)EINVAL;
        return NULL;
    }
    if (max_bytes == 0) {
        *out_err = 0;
        return xylem_arr_new(1, 0);
    }
    FILE *fp = (FILE *)fp_raw;
    XyArray *arr = xylem_arr_new(1, max_bytes);
    errno = 0;
    size_t n = fread(arr->data, 1, (size_t)max_bytes, fp);
    if (n == 0 && ferror(fp)) {
        int saved = errno;
        xylem_arr_free(arr);
        *out_err = (saved > 0) ? (int64_t)saved : 1;
        return NULL;
    }
    arr->len = (int64_t)n;
    *out_err = 0;
    return arr;
}

int64_t xylem_file_chmod(const XyString *path, int64_t mode) {
    if (path->len == 0 || memchr(path->data, '\0', (size_t)path->len) != NULL ||
        mode < 0 || mode > 07777) {
        return (int64_t)EINVAL;
    }
    errno = 0;
    if (chmod((const char *)path->data, (mode_t)mode) != 0) {
        return (errno > 0) ? (int64_t)errno : 1;
    }
    return 0;
}

int64_t xylem_file_lock(void *fp_raw) {
    FILE *fp = (FILE *)fp_raw;
    errno = 0;
    while (flock(fileno(fp), LOCK_EX) != 0) {
        if (errno == EINTR) continue;
        return (errno > 0) ? (int64_t)errno : 1;
    }
    return 0;
}

int64_t xylem_file_try_lock(void *fp_raw, uint8_t *out_locked) {
    FILE *fp = (FILE *)fp_raw;
    *out_locked = 0;
    errno = 0;
    while (flock(fileno(fp), LOCK_EX | LOCK_NB) != 0) {
        if (errno == EINTR) continue;
        if (errno == EWOULDBLOCK || errno == EAGAIN) {
            *out_locked = 0;
            return 0;
        }
        return (errno > 0) ? (int64_t)errno : 1;
    }
    *out_locked = 1;
    return 0;
}

int64_t xylem_file_unlock(void *fp_raw) {
    FILE *fp = (FILE *)fp_raw;
    errno = 0;
    while (flock(fileno(fp), LOCK_UN) != 0) {
        if (errno == EINTR) continue;
        return (errno > 0) ? (int64_t)errno : 1;
    }
    return 0;
}

static volatile sig_atomic_t g_sig_interrupted = 0;

static void xy_sig_interrupt_handler(int sig) {
    (void)sig;
    g_sig_interrupted = 1;
}

void xylem_signal_install_interrupt(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = xy_sig_interrupt_handler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0;
    (void)sigaction(SIGINT, &sa, NULL);
    (void)sigaction(SIGTERM, &sa, NULL);
}

bool xylem_signal_was_interrupted(void) {
    return g_sig_interrupted != 0;
}

void xylem_signal_clear_interrupt(void) {
    g_sig_interrupted = 0;
}

XyArray *xylem_os_random_bytes(int64_t count, int64_t *out_err) {
    if (count < 0) {
        *out_err = (int64_t)EINVAL;
        return NULL;
    }
    XyArray *arr = xylem_arr_new(1, count);
    if (count > 0) {
#if defined(__APPLE__)
        arc4random_buf(arr->data, (size_t)count);
#else
        size_t got = 0;
        while (got < (size_t)count) {
            ssize_t r = getrandom((uint8_t *)arr->data + got, (size_t)count - got, 0);
            if (r < 0) {
                if (errno == EINTR) continue;
                int saved = errno;
                xylem_arr_free(arr);
                *out_err = (saved > 0) ? (int64_t)saved : 1;
                return NULL;
            }
            got += (size_t)r;
        }
#endif
        arr->len = count;
    }
    *out_err = 0;
    return arr;
}
