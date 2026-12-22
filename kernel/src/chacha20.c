/*
 * chacha20.c: boot-seeded ChaCha20 DRBG (RFC 8439 block function, pure GPR integer code)
 * with fast key erasure: after every request the key is replaced by fresh keystream.
 */
#include "kernel.h"

static uint32_t rng_key[8];
static uint64_t rng_ctr;

static inline uint32_t rotl32(uint32_t x, uint32_t n) {
    return (x << n) | (x >> (32u - n));
}

#define QR(a, b, c, d)                       \
    do {                                     \
        x[a] += x[b]; x[d] = rotl32(x[d] ^ x[a], 16); \
        x[c] += x[d]; x[b] = rotl32(x[b] ^ x[c], 12); \
        x[a] += x[b]; x[d] = rotl32(x[d] ^ x[a], 8);  \
        x[c] += x[d]; x[b] = rotl32(x[b] ^ x[c], 7);  \
    } while (0)

static void chacha20_block(const uint32_t key[8], uint64_t ctr, uint32_t out[16]) {
    uint32_t x[16];
    uint32_t s[16];
    s[0] = 0x61707865u;
    s[1] = 0x3320646eu;
    s[2] = 0x79622d32u;
    s[3] = 0x6b206574u;
    for (uint32_t i = 0; i < 8; i++) s[4 + i] = key[i];
    s[12] = (uint32_t)ctr;
    s[13] = (uint32_t)(ctr >> 32);
    s[14] = 0;
    s[15] = 0;
    for (uint32_t i = 0; i < 16; i++) x[i] = s[i];
    for (uint32_t r = 0; r < 10; r++) {
        QR(0, 4, 8, 12);
        QR(1, 5, 9, 13);
        QR(2, 6, 10, 14);
        QR(3, 7, 11, 15);
        QR(0, 5, 10, 15);
        QR(1, 6, 11, 12);
        QR(2, 7, 8, 13);
        QR(3, 4, 9, 14);
    }
    for (uint32_t i = 0; i < 16; i++) out[i] = x[i] + s[i];
}

void rng_init(const uint8_t seed[32]) {
    for (uint32_t i = 0; i < 8; i++) {
        rng_key[i] = (uint32_t)seed[4 * i] | ((uint32_t)seed[4 * i + 1] << 8) |
                     ((uint32_t)seed[4 * i + 2] << 16) | ((uint32_t)seed[4 * i + 3] << 24);
    }
    rng_ctr = 0;
}

void rng_generate(uint8_t *dst, uint64_t len) {
    uint32_t blk[16];
    uint64_t done = 0;
    while (done < len) {
        chacha20_block(rng_key, rng_ctr++, blk);
        for (uint32_t i = 0; i < 64 && done < len; i++, done++) {
            dst[done] = (uint8_t)(blk[i / 4] >> (8u * (i % 4)));
        }
    }
    chacha20_block(rng_key, rng_ctr++, blk);      /* fast key erasure */
    for (uint32_t i = 0; i < 8; i++) rng_key[i] = blk[i];
    rng_ctr = 0;
    for (uint32_t i = 0; i < 16; i++) blk[i] = 0;
}

int64_t sys_getrandom(struct proc *p, uint64_t ubuf, uint64_t len, uint64_t flags) {
    (void)flags;
    if (len > MAX_IO_CHUNK) len = MAX_IO_CHUNK;
    if (uaccess_ok(p, ubuf, len, 1) != 0) return -EFAULT;
    rng_generate(kbuf, len);
    if (copy_to_user(p, ubuf, kbuf, len) != 0) return -EFAULT;
    return (int64_t)len;
}
