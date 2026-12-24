#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ============================================================================
 * Xylem v1 Minimal C/OS Runtime Shim (Milestone 3)
 * - Deterministic trapping (`xylem_trap`)
 * - Tracked heap allocations (`xylem_alloc`, `xylem_free`, `XYLEM_CHECK_LEAKS=1`)
 * - Valid UTF-8 `String` (strict RFC 3629 validation, never silent U+FFFD)
 * - Contiguous owned `Array a` (in-place growth, swap, append, OOB trapping)
 * - Slab-backed `Arena a` (O(1) lookup, stable slab pointers, OOB trapping)
 * - Layer 3 linear IO capabilities (`Console`, `File`) with FD leak tracking
 * ============================================================================ */

static int64_t g_live_allocs = 0;
static int64_t g_live_files = 0;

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
    g_live_allocs += 1;
    return p;
}

void xylem_free(void *p) {
    if (p == NULL) {
        return;
    }
    g_live_allocs -= 1;
    if (g_live_allocs < 0) {
        xylem_trap("double free detected");
    }
    free(p);
}

void xylem_check_leaks_if_enabled(void) {
    const char *env = getenv("XYLEM_CHECK_LEAKS");
    if (env != NULL && strcmp(env, "1") == 0) {
        if (g_live_allocs != 0 || g_live_files != 0) {
            fprintf(stderr,
                    "xylem leak check failed: live_allocs=%" PRId64 ", live_files=%" PRId64 "\n",
                    g_live_allocs, g_live_files);
            fflush(stderr);
            abort();
        }
    }
}

/* ========================== Printing helpers ========================== */

void xylem_print_i64(int64_t val) {
    printf("%" PRId64 "\n", val);
}

void xylem_print_byte(uint8_t val) {
    printf("%u\n", (unsigned)val);
}

void xylem_print_f64(double val) {
    printf("%f\n", val);
}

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

/* ========================== Slab-Backed Arena ========================== */

#define XY_ARENA_SLAB_ELEMS 64

typedef struct XyArena {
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
    a->len = 0;
    a->elem_size = elem_size;
    a->slab_count = 0;
    a->slab_cap = 0;
    a->slabs = NULL;
    return a;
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

/* ========================== Layer 3 Linear IO ========================== */

void xylem_console_print(const XyString *s) {
    xylem_print_str(s);
}

void xylem_console_print_int(int64_t n) {
    xylem_print_i64(n);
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
    g_live_files += 1;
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
    g_live_files += 1;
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
    g_live_files -= 1;
    if (g_live_files < 0) {
        xylem_trap("double close of File detected");
    }
    errno = 0;
    if (fclose(fp) != 0) {
        int saved_errno = errno;
        return (saved_errno > 0) ? (int64_t)saved_errno : 1;
    }
    return 0;
}
