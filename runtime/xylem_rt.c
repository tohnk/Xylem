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

void xylem_print_i64(int64_t val) {
    printf("%" PRId64 "\n", val);
}

void xylem_print_bool(bool val) {
    printf("%s\n", val ? "True" : "False");
}

void xylem_print_unit(void) {
    printf("()\n");
}
