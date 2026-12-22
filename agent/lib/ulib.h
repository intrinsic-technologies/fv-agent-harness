/* Freestanding helpers shared by the guest programs. */
#ifndef METAL_ULIB_H
#define METAL_ULIB_H

#include <stddef.h>
#include <stdint.h>

void *memcpy(void *dst, const void *src, size_t n);
void *memmove(void *dst, const void *src, size_t n);
void *memset(void *dst, int byte, size_t n);
int memcmp(const void *a, const void *b, size_t n);
size_t strlen(const char *s);
int strcmp(const char *a, const char *b);
int strncmp(const char *a, const char *b, size_t n);
char *strchr(const char *s, int c);

/* The JSON reader accepts exactly these four whitespace bytes.
 * A chain of comparisons becomes a 0x100002600 bit mask, which our proof
 * tooling takes for a function pointer inside .text. */
static inline int is_reader_space(char c) {
    static const uint8_t space[256] = {[' '] = 1, ['\n'] = 1, ['\r'] = 1, ['\t'] = 1};
    return space[(unsigned char)c];
}

/* Growable-by-capacity byte buffer over caller storage. Appends past cap are dropped and
 * flag overflow, so a formatted line is always terminated and bounded. */
struct buf {
    char *p;
    size_t len, cap;
    int overflow;
};
#define BUF_INIT(storage) { (storage), 0, sizeof(storage), 0 }
void buf_reset(struct buf *b);
void buf_put(struct buf *b, const void *data, size_t n);
void buf_str(struct buf *b, const char *s);
void buf_ch(struct buf *b, char c);
void buf_dec(struct buf *b, int64_t v);
void buf_udec(struct buf *b, uint64_t v);
void buf_hex(struct buf *b, uint64_t v, int digits);
void buf_hexbytes(struct buf *b, const uint8_t *p, size_t n);
void buf_ip(struct buf *b, uint32_t ip_be);
void buf_mac(struct buf *b, const uint8_t mac[6]);
/* JSON string body escaping (no surrounding quotes). */
void buf_json_esc(struct buf *b, const char *s, size_t n);
const char *buf_cstr(struct buf *b);   /* NUL-terminates (within cap) and returns p */

const char *errno_name(long neg_errno);

static inline uint16_t rd_be16(const uint8_t *p) { return (uint16_t)(((uint16_t)p[0] << 8) | p[1]); }
static inline uint32_t rd_be32(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | p[3];
}
static inline void wr_be16(uint8_t *p, uint16_t v) { p[0] = (uint8_t)(v >> 8); p[1] = (uint8_t)v; }
static inline void wr_be32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v >> 24); p[1] = (uint8_t)(v >> 16); p[2] = (uint8_t)(v >> 8); p[3] = (uint8_t)v;
}

void con_write(const char *s, size_t n);
void con_puts(const char *s);
void con_line(struct buf *b);     /* writes b + "\n" in one syscall, then resets b */
uint64_t now_ns(void);
long read_exact(long fd, void *p, size_t n);
long write_full(long fd, const void *p, size_t n);
#endif
