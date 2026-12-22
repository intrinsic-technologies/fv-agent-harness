#ifndef FV_JOB_PIPE_H
#define FV_JOB_PIPE_H

#include <stdint.h>
#include "core_wire.h"
#include "../lib/sys.h"
_Static_assert(SYS_READ == 0 && SYS_WRITE == 1 && SYS_EXIT_GROUP == 25, "guest ABI");
_Static_assert(CORE_CHUNK <= MAX_IO_CHUNK, "guest pipe chunk");

/* The read ends have even fd numbers. Return zero only for a clean EOF
 * before the first byte. No retry of a failed or partially sent record. */
static inline int move_bytes(unsigned fd, uint8_t *p, unsigned size) {
    for (unsigned i = 0; i < size;) {
        unsigned want = size - i < CORE_CHUNK ? size - i : CORE_CHUNK;
        long n = (fd & 1) ? k_write(fd, p + i, want) : k_read(fd, p + i, want);
        if (n <= 0 || n > want) return !n && !(fd & 1) && !i ? 0 : -1;
        i += (unsigned)n;
    }
    return 1;
}

static inline unsigned decode_size(const uint8_t *b) {
    return b[0] | (unsigned)b[1] << 8 | (unsigned)b[2] << 16 | (unsigned)b[3] << 24;
}

static inline void encode_size(uint8_t *b, unsigned n) {
    for (unsigned i = 0; i < 4; ++i) b[i] = (uint8_t)(n >> (8 * i));
}

#endif
