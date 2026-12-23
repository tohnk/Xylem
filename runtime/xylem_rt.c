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
