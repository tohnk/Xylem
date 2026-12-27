#include <errno.h>
#include <inttypes.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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
static _Atomic int64_t g_next_heap_uid = 1;

static int64_t xylem_next_uid(void) {
    return atomic_fetch_add_explicit(&g_next_heap_uid, 1, memory_order_relaxed);
}

/* Immediate deterministic trap for unproved Layer 2/3 runtime invariant violations. */
__attribute__((noreturn))
void xylem_trap(const char *msg) {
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
    return p;
}

void xylem_free(void *p) {
    if (p == NULL) {
        return;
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
double xylem_f64_atan2(double y, double x) { return atan2(y, x); }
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
float xylem_f32_atan2(float y, float x) { return atan2f(y, x); }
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

XyString *xylem_str_append(XyString *a, XyString *b) {
    if (a->len > INT64_MAX - b->len - 1) {
        xylem_trap("string length overflow");
    }
    int64_t total = a->len + b->len;
    XyString *out = (XyString *)xylem_alloc((int64_t)sizeof(XyString));
    uint8_t *buf = (uint8_t *)xylem_alloc(total + 1);
    if (a->len > 0) {
        memcpy(buf, a->data, (size_t)a->len);
    }
    if (b->len > 0) {
        memcpy(buf + a->len, b->data, (size_t)b->len);
    }
    buf[total] = '\0';
    out->len = total;
    out->data = buf;
    xylem_str_free(a);
    xylem_str_free(b);
    return out;
}

XyString *xylem_str_from_int(int64_t n) {
    char buf[32];
    int written = snprintf(buf, sizeof(buf), "%" PRId64, n);
    if (written < 0) {
        xylem_trap("failed to format int");
    }
    return xylem_str_from_lit((const uint8_t *)buf, (int64_t)written);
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

/* ========================== Slab-Backed Arena (Stage 2: Runtime-Tagged UID) ========================== */

#define XY_ARENA_SLAB_ELEMS 64

typedef struct XyArena {
    int64_t uid;
    int64_t len;
    int64_t elem_size;
    int64_t slab_count;
    int64_t slab_cap;
    uint8_t **slabs;
} XyArena;

XyArena *xylem_arena_new(int64_t elem_size) {
    if (elem_size <= 0) {
        elem_size = 1;
    }
    XyArena *a = (XyArena *)xylem_alloc((int64_t)sizeof(XyArena));
    a->uid = xylem_next_uid();
    a->len = 0;
    a->elem_size = elem_size;
    a->slab_count = 0;
    a->slab_cap = 0;
    a->slabs = NULL;
    return a;
}

int64_t xylem_arena_uid(const XyArena *a) {
    return a->uid;
}

void xylem_arena_set_uid(XyArena *a, int64_t uid) {
    a->uid = uid;
}

int64_t xylem_arena_len(const XyArena *a) {
    return a->len;
}

void *xylem_arena_alloc_slot(XyArena *a, int64_t *out_id) {
    if (a->len == INT64_MAX) {
        xylem_trap("arena length overflow");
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
    *out_id = id;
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

void *xylem_arena_slot_ptr_checked(const XyArena *a, int64_t id_uid, int64_t idx) {
    if (id_uid != a->uid || idx < 0 || idx >= a->len) {
        xylem_trap("invalid handle");
    }
    int64_t slab_idx = idx / XY_ARENA_SLAB_ELEMS;
    int64_t offset = idx % XY_ARENA_SLAB_ELEMS;
    return (void *)(a->slabs[slab_idx] + (size_t)offset * (size_t)a->elem_size);
}

void *xylem_arena_try_slot_ptr(const XyArena *a, int64_t id_uid, int64_t idx) {
    if (id_uid != a->uid || idx < 0 || idx >= a->len) {
        return NULL;
    }
    int64_t slab_idx = idx / XY_ARENA_SLAB_ELEMS;
    int64_t offset = idx % XY_ARENA_SLAB_ELEMS;
    return (void *)(a->slabs[slab_idx] + (size_t)offset * (size_t)a->elem_size);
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

/* ========================== Stage 2: Generational SlotMap ========================== */

typedef struct XySlotMap {
    int64_t uid;
    int64_t elem_size;
    int64_t len;       /* live count */
    int64_t cap;       /* allocated slot capacity */
    int64_t *gens;     /* per-slot generation counter */
    uint8_t *occupied; /* 1 if live, 0 if free */
    uint8_t *data;     /* contiguous elem storage */
    int64_t *free_stack;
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
    sm->cap = 0;
    sm->gens = NULL;
    sm->occupied = NULL;
    sm->data = NULL;
    sm->free_stack = NULL;
    sm->free_len = 0;
    sm->free_cap = 0;
    return sm;
}

int64_t xylem_slotmap_uid(const XySlotMap *sm) {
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

void *xylem_slotmap_insert_slot(XySlotMap *sm, int64_t *out_idx, int64_t *out_gen) {
    int64_t idx;
    if (sm->free_len > 0) {
        sm->free_len -= 1;
        idx = sm->free_stack[sm->free_len];
    } else {
        if (sm->cap == INT64_MAX) {
            xylem_trap("slotmap capacity overflow");
        }
        int64_t old_cap = sm->cap;
        int64_t new_cap = (old_cap == 0) ? 8 : (old_cap > INT64_MAX / 2 ? xylem_trap("slotmap capacity overflow"), 0 : old_cap * 2);
        int64_t *ngens = (int64_t *)xylem_alloc(xylem_checked_mul_i64(new_cap, (int64_t)sizeof(int64_t), "slotmap gens overflow"));
        uint8_t *nocc = (uint8_t *)xylem_alloc(new_cap);
        uint8_t *ndata = (uint8_t *)xylem_alloc(xylem_checked_mul_i64(new_cap, sm->elem_size, "slotmap data overflow"));
        if (old_cap > 0) {
            memcpy(ngens, sm->gens, (size_t)old_cap * sizeof(int64_t));
            memcpy(nocc, sm->occupied, (size_t)old_cap);
            memcpy(ndata, sm->data, (size_t)old_cap * (size_t)sm->elem_size);
        }
        xylem_free(sm->gens);
        xylem_free(sm->occupied);
        xylem_free(sm->data);
        sm->gens = ngens;
        sm->occupied = nocc;
        sm->data = ndata;
        /* Push newly grown slots [old_cap + 1 .. new_cap - 1] onto freelist in reverse so allocations grow sequentially */
        int64_t add_free = (new_cap - old_cap) - 1;
        if (add_free > 0) {
            int64_t need = sm->free_len + add_free;
            if (need > sm->free_cap) {
                int64_t nfc = need;
                int64_t *nfs = (int64_t *)xylem_alloc(xylem_checked_mul_i64(nfc, (int64_t)sizeof(int64_t), "slotmap freelist overflow"));
                if (sm->free_len > 0) {
                    memcpy(nfs, sm->free_stack, (size_t)sm->free_len * sizeof(int64_t));
                }
                xylem_free(sm->free_stack);
                sm->free_stack = nfs;
                sm->free_cap = nfc;
            }
            for (int64_t k = new_cap - 1; k > old_cap; k--) {
                sm->free_stack[sm->free_len++] = k;
            }
        }
        sm->cap = new_cap;
        idx = old_cap;
    }
    sm->occupied[idx] = 1;
    sm->len += 1;
    *out_idx = idx;
    *out_gen = sm->gens[idx];
    return (void *)(sm->data + (size_t)idx * (size_t)sm->elem_size);
}

void *xylem_slotmap_try_slot_ptr(const XySlotMap *sm, int64_t id_uid, int64_t idx, int64_t gen) {
    if (id_uid != sm->uid || idx < 0 || idx >= sm->cap) {
        return NULL;
    }
    if (sm->occupied[idx] == 0 || sm->gens[idx] != gen) {
        return NULL;
    }
    return (void *)(sm->data + (size_t)idx * (size_t)sm->elem_size);
}

bool xylem_slotmap_remove_slot(XySlotMap *sm, int64_t id_uid, int64_t idx, int64_t gen, void *out_elem) {
    if (id_uid != sm->uid || idx < 0 || idx >= sm->cap) {
        return false;
    }
    if (sm->occupied[idx] == 0 || sm->gens[idx] != gen) {
        return false;
    }
    memcpy(out_elem, sm->data + (size_t)idx * (size_t)sm->elem_size, (size_t)sm->elem_size);
    sm->occupied[idx] = 0;
    if (sm->gens[idx] == INT64_MAX) {
        xylem_trap("slotmap generation overflow");
    }
    sm->gens[idx] += 1;
    sm->len -= 1;
    if (sm->free_len >= sm->free_cap) {
        int64_t nfc = (sm->free_cap == 0) ? 8 : sm->free_cap * 2;
        int64_t *nfs = (int64_t *)xylem_alloc(xylem_checked_mul_i64(nfc, (int64_t)sizeof(int64_t), "slotmap freelist overflow"));
        if (sm->free_len > 0) {
            memcpy(nfs, sm->free_stack, (size_t)sm->free_len * sizeof(int64_t));
        }
        xylem_free(sm->free_stack);
        sm->free_stack = nfs;
        sm->free_cap = nfc;
    }
    sm->free_stack[sm->free_len++] = idx;
    return true;
}

XySlotMap *xylem_slotmap_clone_shell(const XySlotMap *src) {
    XySlotMap *dst = (XySlotMap *)xylem_alloc((int64_t)sizeof(XySlotMap));
    dst->uid = src->uid;
    dst->elem_size = src->elem_size;
    dst->len = src->len;
    dst->cap = src->cap;
    dst->free_len = src->free_len;
    dst->free_cap = src->free_cap;
    if (src->cap > 0) {
        dst->gens = (int64_t *)xylem_alloc(xylem_checked_mul_i64(src->cap, (int64_t)sizeof(int64_t), "slotmap clone gens overflow"));
        dst->occupied = (uint8_t *)xylem_alloc(src->cap);
        dst->data = (uint8_t *)xylem_alloc(xylem_checked_mul_i64(src->cap, src->elem_size, "slotmap clone data overflow"));
        memcpy(dst->gens, src->gens, (size_t)src->cap * sizeof(int64_t));
        memcpy(dst->occupied, src->occupied, (size_t)src->cap);
        memcpy(dst->data, src->data, (size_t)src->cap * (size_t)src->elem_size);
    }
    if (src->free_cap > 0) {
        dst->free_stack = (int64_t *)xylem_alloc(xylem_checked_mul_i64(src->free_cap, (int64_t)sizeof(int64_t), "slotmap clone freelist overflow"));
        if (src->free_len > 0) {
            memcpy(dst->free_stack, src->free_stack, (size_t)src->free_len * sizeof(int64_t));
        }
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
    xylem_free(sm->free_stack);
    xylem_free(sm);
}

/* ========================== Stage 2: Generational SecondaryMap ========================== */

typedef struct XySecondaryMap {
    int64_t uid;
    int64_t elem_size;
    int64_t len;       /* live occupied count */
    int64_t cap;       /* allocated slot capacity */
    int64_t *gens;     /* max observed generation per slot (-1 if never written) */
    uint8_t *occupied; /* 1 if live, 0 if empty */
    uint8_t *data;     /* contiguous elem storage */
} XySecondaryMap;

XySecondaryMap *xylem_secmap_new(int64_t uid, int64_t elem_size) {
    if (elem_size <= 0) {
        elem_size = 1;
    }
    XySecondaryMap *sec = (XySecondaryMap *)xylem_alloc((int64_t)sizeof(XySecondaryMap));
    sec->uid = uid;
    sec->elem_size = elem_size;
    sec->len = 0;
    sec->cap = 0;
    sec->gens = NULL;
    sec->occupied = NULL;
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
    return sec->occupied[idx] != 0;
}

void *xylem_secmap_slot_ptr_raw(const XySecondaryMap *sec, int64_t idx) {
    return (void *)(sec->data + (size_t)idx * (size_t)sec->elem_size);
}

void *xylem_secmap_prepare_set(XySecondaryMap *sec, int64_t id_uid, int64_t idx, int64_t gen, bool *out_was_occupied) {
    if (id_uid != sec->uid || idx < 0) {
        xylem_trap("invalid handle");
    }
    if (idx >= sec->cap) {
        int64_t old_cap = sec->cap;
        int64_t new_cap = (old_cap == 0) ? 8 : old_cap;
        while (new_cap <= idx) {
            if (new_cap > INT64_MAX / 2) {
                xylem_trap("secondary map capacity overflow");
            }
            new_cap *= 2;
        }
        int64_t *ngens = (int64_t *)xylem_alloc(xylem_checked_mul_i64(new_cap, (int64_t)sizeof(int64_t), "secmap gens overflow"));
        uint8_t *nocc = (uint8_t *)xylem_alloc(new_cap);
        uint8_t *ndata = (uint8_t *)xylem_alloc(xylem_checked_mul_i64(new_cap, sec->elem_size, "secmap data overflow"));
        if (old_cap > 0) {
            memcpy(ngens, sec->gens, (size_t)old_cap * sizeof(int64_t));
            memcpy(nocc, sec->occupied, (size_t)old_cap);
            memcpy(ndata, sec->data, (size_t)old_cap * (size_t)sec->elem_size);
        }
        for (int64_t i = old_cap; i < new_cap; i++) {
            ngens[i] = -1;
            nocc[i] = 0;
        }
        xylem_free(sec->gens);
        xylem_free(sec->occupied);
        xylem_free(sec->data);
        sec->gens = ngens;
        sec->occupied = nocc;
        sec->data = ndata;
        sec->cap = new_cap;
    }
    if (gen < sec->gens[idx]) {
        xylem_trap("invalid handle");
    }
    bool was_occ = (sec->occupied[idx] != 0);
    *out_was_occupied = was_occ;
    if (!was_occ) {
        sec->occupied[idx] = 1;
        sec->len += 1;
    }
    sec->gens[idx] = gen;
    return (void *)(sec->data + (size_t)idx * (size_t)sec->elem_size);
}

void *xylem_secmap_try_slot_ptr(const XySecondaryMap *sec, int64_t id_uid, int64_t idx, int64_t gen) {
    if (id_uid != sec->uid || idx < 0 || idx >= sec->cap) {
        return NULL;
    }
    if (sec->occupied[idx] == 0 || sec->gens[idx] != gen) {
        return NULL;
    }
    return (void *)(sec->data + (size_t)idx * (size_t)sec->elem_size);
}

bool xylem_secmap_remove_slot(XySecondaryMap *sec, int64_t id_uid, int64_t idx, int64_t gen, void *out_elem) {
    if (id_uid != sec->uid || idx < 0 || idx >= sec->cap) {
        return false;
    }
    if (sec->occupied[idx] == 0 || sec->gens[idx] != gen) {
        return false;
    }
    memcpy(out_elem, sec->data + (size_t)idx * (size_t)sec->elem_size, (size_t)sec->elem_size);
    sec->occupied[idx] = 0;
    sec->len -= 1;
    return true;
}

void xylem_secmap_clear_meta(XySecondaryMap *sec) {
    if (sec->cap > 0 && sec->occupied != NULL) {
        memset(sec->occupied, 0, (size_t)sec->cap);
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
    dst->occupied = NULL;
    dst->data = NULL;
    if (src->cap > 0) {
        dst->gens = (int64_t *)xylem_alloc(xylem_checked_mul_i64(src->cap, (int64_t)sizeof(int64_t), "secmap clone gens overflow"));
        dst->occupied = (uint8_t *)xylem_alloc(src->cap);
        dst->data = (uint8_t *)xylem_alloc(xylem_checked_mul_i64(src->cap, src->elem_size, "secmap clone data overflow"));
        memcpy(dst->gens, src->gens, (size_t)src->cap * sizeof(int64_t));
        memcpy(dst->occupied, src->occupied, (size_t)src->cap);
        memcpy(dst->data, src->data, (size_t)src->cap * (size_t)src->elem_size);
    }
    return dst;
}

void xylem_secmap_free(XySecondaryMap *sec) {
    if (sec == NULL) {
        return;
    }
    xylem_free(sec->gens);
    xylem_free(sec->occupied);
    xylem_free(sec->data);
    xylem_free(sec);
}

/* ========================== Stage 2: GcArena Cheney BFS Scratch ========================== */

typedef struct XyGcBfs {
    int64_t old_uid;
    int64_t new_uid;
    int64_t old_len;
    int64_t live_count;
    int64_t q_head;
    int64_t *fwd;   /* old_idx -> new_idx (-1 if unreachable) */
    int64_t *order; /* new_idx -> old_idx (also acts as BFS queue!) */
} XyGcBfs;

XyGcBfs *xylem_gc_bfs_new(int64_t old_uid, int64_t new_uid, int64_t old_len) {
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

void xylem_gc_bfs_mark(XyGcBfs *b, int64_t id_uid, int64_t idx) {
    if (id_uid != b->old_uid || idx < 0 || idx >= b->old_len) {
        xylem_trap("invalid handle");
    }
    if (b->fwd[idx] < 0) {
        int64_t nidx = b->live_count;
        b->fwd[idx] = nidx;
        b->order[nidx] = idx;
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

int64_t xylem_gc_bfs_remap_idx(const XyGcBfs *b, int64_t id_uid, int64_t idx) {
    if (id_uid != b->old_uid || idx < 0 || idx >= b->old_len || b->fwd[idx] < 0) {
        xylem_trap("invalid handle");
    }
    return b->fwd[idx];
}

int64_t xylem_gc_bfs_new_uid(const XyGcBfs *b) {
    return b->new_uid;
}

void xylem_gc_bfs_free(XyGcBfs *b) {
    if (b == NULL) {
        return;
    }
    xylem_free(b->fwd);
    xylem_free(b->order);
    xylem_free(b);
}

/* ========================== Stage 3: Scoped Fork-Join (`Par`) ========================== */

typedef struct XyParJoinArg {
    void (*fn)(void *);
    void *ctx;
} XyParJoinArg;

static void *xylem_par_join_trampoline(void *raw) {
    XyParJoinArg *a = (XyParJoinArg *)raw;
    a->fn(a->ctx);
    return NULL;
}

void xylem_par_join_run(void (*fn1)(void *), void *ctx1, void (*fn2)(void *), void *ctx2) {
    pthread_t th;
    XyParJoinArg arg2 = { fn2, ctx2 };
    if (pthread_create(&th, NULL, xylem_par_join_trampoline, &arg2) != 0) {
        /* Fallback to sequential execution if thread creation fails */
        fn1(ctx1);
        fn2(ctx2);
        return;
    }
    fn1(ctx1);
    pthread_join(th, NULL);
}

typedef struct XyParChunkArg {
    void (*fn)(void *, int64_t, int64_t);
    void *ctx;
    int64_t start;
    int64_t end;
} XyParChunkArg;

static void *xylem_par_chunk_trampoline(void *raw) {
    XyParChunkArg *a = (XyParChunkArg *)raw;
    a->fn(a->ctx, a->start, a->end);
    return NULL;
}

void xylem_par_for(int64_t count, void (*fn)(void *, int64_t, int64_t), void *ctx) {
    if (count <= 0) {
        return;
    }
    int64_t workers = (count < 4) ? count : 4;
    if (workers <= 1) {
        fn(ctx, 0, count);
        return;
    }
    pthread_t threads[4];
    XyParChunkArg args[4];
    int64_t chunk = (count + workers - 1) / workers;
    int64_t spawned = 0;
    for (int64_t w = 1; w < workers; w++) {
        int64_t s = w * chunk;
        if (s >= count) {
            break;
        }
        int64_t e = s + chunk;
        if (e > count) {
            e = count;
        }
        args[w].fn = fn;
        args[w].ctx = ctx;
        args[w].start = s;
        args[w].end = e;
        if (pthread_create(&threads[spawned], NULL, xylem_par_chunk_trampoline, &args[w]) == 0) {
            spawned += 1;
        } else {
            fn(ctx, s, e);
        }
    }
    int64_t e0 = chunk < count ? chunk : count;
    fn(ctx, 0, e0);
    for (int64_t i = 0; i < spawned; i++) {
        pthread_join(threads[i], NULL);
    }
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
    XyChanNode *head;
    XyChanNode *tail;
} XyChannel;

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
    pthread_cond_init(&ch->cv, NULL);
    ch->elem_size = elem_size;
    ch->drop_elem = drop_elem;
    ch->sender_count = 1;
    ch->receiver_open = true;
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
    pthread_mutex_unlock(&ch->mu);
    return true;
}

void xylem_chan_close_sender(XyChannel *ch) {
    pthread_mutex_lock(&ch->mu);
    ch->sender_count -= 1;
    bool destroy = (ch->sender_count == 0 && !ch->receiver_open);
    pthread_cond_broadcast(&ch->cv);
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

bool xylem_chan_try_recv(XyChannel *ch, void *out_elem) {
    pthread_mutex_lock(&ch->mu);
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
    pthread_cond_init(&rc->cv, NULL);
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

/* ========================== Layer 3 Linear IO ========================== */

void xylem_console_print(const XyString *s) {
    xylem_print_str(s);
}

void xylem_console_print_int(int64_t n) {
    xylem_print_i64(n);
}

/* Read one line from stdin (stripping trailing \n and optional \r\n).
 * On Ok: returns non-NULL XyString* and sets *out_err = 0.
 * On clean EOF (0 bytes before EOF): returns NULL and sets *out_err = 0.
 * On OS I/O error: returns NULL and sets *out_err > 0 (POSIX errno).
 * On invalid UTF-8 at byte offset `bad`: returns NULL and sets *out_err = -(bad + 1) (< 0). */
XyString *xylem_console_read_line(int64_t *out_err) {
    int64_t cap = 128;
    int64_t len = 0;
    uint8_t *buf = (uint8_t *)xylem_alloc(cap);
    bool got_any = false;
    for (;;) {
        errno = 0;
        int ch = fgetc(stdin);
        if (ch == EOF) {
            if (ferror(stdin)) {
                int saved_errno = errno;
                xylem_free(buf);
                *out_err = (saved_errno > 0) ? (int64_t)saved_errno : 1;
                return NULL;
            }
            if (!got_any) {
                xylem_free(buf);
                *out_err = 0;
                return NULL;
            }
            break;
        }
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
        buf[len++] = (uint8_t)ch;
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
