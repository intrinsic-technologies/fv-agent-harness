#include "ulib.h"
#include "sys.h"

void *memcpy(void *dst, const void *src, size_t n) {
    unsigned char *d = dst;
    const unsigned char *s = src;
    for (size_t i = 0; i < n; ++i) d[i] = s[i];
    return dst;
}

void *memmove(void *dst, const void *src, size_t n) {
    unsigned char *d = dst;
    const unsigned char *s = src;
    if (d < s) {
        for (size_t i = 0; i < n; ++i) d[i] = s[i];
    } else if (d > s) {
        for (size_t i = n; i > 0; --i) d[i - 1] = s[i - 1];
    }
    return dst;
}

void *memset(void *dst, int byte, size_t n) {
    unsigned char *d = dst;
    for (size_t i = 0; i < n; ++i) d[i] = (unsigned char)byte;
    return dst;
}

int memcmp(const void *a, const void *b, size_t n) {
    const unsigned char *x = a, *y = b;
    for (size_t i = 0; i < n; ++i)
        if (x[i] != y[i]) return x[i] - y[i];
    return 0;
}

size_t strlen(const char *s) {
    size_t n = 0;
    while (s[n]) ++n;
    return n;
}

int strcmp(const char *a, const char *b) {
    while (*a && *a == *b) { ++a; ++b; }
    return (unsigned char)*a - (unsigned char)*b;
}

int strncmp(const char *a, const char *b, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        int diff = (unsigned char)a[i] - (unsigned char)b[i];
        if (diff || !a[i]) return diff;
    }
    return 0;
}

char *strchr(const char *s, int c) {
    for (;; ++s) {
        if (*s == (char)c) return (char *)s;
        if (!*s) return 0;
    }
}

/* The console routines reference buf_reset before write_full. This order
 * fixes the function layout of the pinned tools image with Clang 18. */
void con_write(const char *s, size_t n) {
    while (n) {
        long w = k_write(2, s, n);
        if (w <= 0) return;
        s += w;
        n -= (size_t)w;
    }
}

void con_puts(const char *s) { con_write(s, strlen(s)); }

void con_line(struct buf *b) {
    if (b->len < b->cap) b->p[b->len++] = '\n';
    else b->p[b->cap - 1] = '\n';
    con_write(b->p, b->len);
    buf_reset(b);
}

uint64_t now_ns(void) {
    struct k_timespec ts;
    if (k_clock_gettime(CLOCK_MONOTONIC, &ts) < 0) return 0;
    return ts.tv_sec * 1000000000ULL + ts.tv_nsec;
}

static long wait_fd(long fd, short events) {
    struct k_pollfd p = {(int32_t)fd, events, 0};
    long rc;
    do { rc = k_poll(&p, 1, -1); } while (rc == 0 || rc == -EAGAIN);
    return rc;
}

long read_exact(long fd, void *p, size_t n) {
    uint8_t *d = p;
    size_t got = 0;
    while (got < n) {
        long r = k_read(fd, d + got, n - got);
        if (r == -EAGAIN) {
            long w = wait_fd(fd, POLLIN);
            if (w < 0) return w;
            continue;
        }
        if (r < 0) return r;
        if (r == 0) return got ? -EIO : 0;
        got += (size_t)r;
    }
    return (long)got;
}

long write_full(long fd, const void *p, size_t n) {
    const uint8_t *s = p;
    size_t done = 0;
    while (done < n) {
        long w = k_write(fd, s + done, n - done);
        if (w == -EAGAIN) {
            long r = wait_fd(fd, POLLOUT);
            if (r < 0) return r;
            continue;
        }
        if (w < 0) return w;
        if (w == 0) return -EIO;
        done += (size_t)w;
    }
    return (long)done;
}

void buf_reset(struct buf *b) {
    b->len = 0;
    b->overflow = 0;
}

void buf_put(struct buf *b, const void *data, size_t n) {
    size_t room = b->cap > b->len + 1 ? b->cap - b->len - 1 : 0;   /* keep one byte for NUL */
    if (n > room) {
        n = room;
        b->overflow = 1;
    }
    memcpy(b->p + b->len, data, n);
    b->len += n;
}

void buf_str(struct buf *b, const char *s) { buf_put(b, s, strlen(s)); }
void buf_ch(struct buf *b, char c) { buf_put(b, &c, 1); }

void buf_udec(struct buf *b, uint64_t v) {
    char d[21];
    int i = 21;
    do { d[--i] = (char)('0' + v % 10); v /= 10; } while (v);
    buf_put(b, d + i, (size_t)(21 - i));
}

void buf_dec(struct buf *b, int64_t v) {
    if (v < 0) {
        buf_ch(b, '-');
        buf_udec(b, 0 - (uint64_t)v);
    } else {
        buf_udec(b, (uint64_t)v);
    }
}

void buf_hex(struct buf *b, uint64_t v, int digits) {
    static const char hx[] = "0123456789abcdef";
    for (int i = digits - 1; i >= 0; --i) buf_ch(b, hx[(v >> (4 * i)) & 15]);
}

void buf_hexbytes(struct buf *b, const uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; ++i) buf_hex(b, p[i], 2);
}

void buf_ip(struct buf *b, uint32_t ip) {
    buf_udec(b, ip >> 24); buf_ch(b, '.');
    buf_udec(b, (ip >> 16) & 255); buf_ch(b, '.');
    buf_udec(b, (ip >> 8) & 255); buf_ch(b, '.');
    buf_udec(b, ip & 255);
}

void buf_mac(struct buf *b, const uint8_t m[6]) {
    for (int i = 0; i < 6; ++i) {
        if (i) buf_ch(b, ':');
        buf_hex(b, m[i], 2);
    }
}

void buf_json_esc(struct buf *b, const char *s, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c == '"') buf_str(b, "\\\"");
        else if (c == '\\') buf_str(b, "\\\\");
        else if (c == '\n') buf_str(b, "\\n");
        else if (c == '\r') buf_str(b, "\\r");
        else if (c == '\t') buf_str(b, "\\t");
        else if (c < 0x20) { buf_str(b, "\\u00"); buf_hex(b, c, 2); }
        else buf_ch(b, (char)c);
    }
}

const char *buf_cstr(struct buf *b) {
    if (b->len < b->cap) b->p[b->len] = 0;
    else b->p[b->cap - 1] = 0;
    return b->p;
}

const char *errno_name(long e) {
    switch (-e) {
    case 1: return "EPERM";
    case 2: return "ENOENT";
    case 5: return "EIO";
    case 8: return "ENOEXEC";
    case 9: return "EBADF";
    case 10: return "ECHILD";
    case 11: return "EAGAIN";
    case 12: return "ENOMEM";
    case 13: return "EACCES";
    case 14: return "EFAULT";
    case 17: return "EEXIST";
    case 20: return "ENOTDIR";
    case 21: return "EISDIR";
    case 22: return "EINVAL";
    case 24: return "EMFILE";
    case 28: return "ENOSPC";
    case 32: return "EPIPE";
    case 38: return "ENOSYS";
    case 39: return "ENOTEMPTY";
    default: return "E?";
    }
}
