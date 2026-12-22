/* lib.c: freestanding byte/page primitives (the compiler may emit memcpy/memset calls). */
#include "kernel.h"

uint8_t kbuf[MAX_IO_CHUNK];   /* single bounce buffer: syscalls never nest */

void *memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0; i < n; i++) d[i] = s[i];
    return dst;
}

void *memmove(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    if (d < s) {
        for (size_t i = 0; i < n; i++) d[i] = s[i];
    } else {
        for (size_t i = n; i > 0; i--) d[i - 1] = s[i - 1];
    }
    return dst;
}

void *memset(void *dst, int c, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    for (size_t i = 0; i < n; i++) d[i] = (uint8_t)c;
    return dst;
}

int memcmp(const void *a, const void *b, size_t n) {
    const uint8_t *x = (const uint8_t *)a;
    const uint8_t *y = (const uint8_t *)b;
    for (size_t i = 0; i < n; i++) {
        if (x[i] != y[i]) return (int)x[i] - (int)y[i];
    }
    return 0;
}

void kzero_page(uint64_t pa) {
    uint64_t *d = (uint64_t *)kva(pa);
    for (uint32_t i = 0; i < PAGE_SIZE / 8; i++) d[i] = 0;
}

void kcopy_page(uint64_t dst_pa, uint64_t src_pa) {
    uint64_t *d = (uint64_t *)kva(dst_pa);
    const uint64_t *s = (const uint64_t *)kva(src_pa);
    for (uint32_t i = 0; i < PAGE_SIZE / 8; i++) d[i] = s[i];
}

uint64_t kstrnlen(const char *s, uint64_t max) {
    uint64_t n = 0;
    while (n < max && s[n] != 0) n++;
    return n;
}

int kstreq(const char *a, const char *b) {
    for (uint32_t i = 0; i < 64; i++) {
        if (a[i] != b[i]) return 0;
        if (a[i] == 0) return 1;
    }
    return 0;
}

/* Reached only if the kernel's own state is inconsistent. Spins with IF = 0 (no HLT). */
void kernel_panic(void) {
    for (;;) {
        __asm__ volatile("" ::: "memory");
    }
}
