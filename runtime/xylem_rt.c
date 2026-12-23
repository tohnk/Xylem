#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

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

void *xylem_alloc(int64_t bytes) {
    size_t n = (bytes <= 0) ? 1 : (size_t)bytes;
    void *p = calloc(1, n);
    if (p == NULL) {
        xylem_trap("out of memory");
    }
    return p;
}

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
    if (val < 0x80) {
        printf("'%c'\n", (char)val);
    } else {
        printf("'U+%04" PRIX32 "'\n", val);
    }
}

void xylem_print_unit(void) {
    printf("()\n");
}
