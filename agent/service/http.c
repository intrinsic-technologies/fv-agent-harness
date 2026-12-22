/* A bounded HTTP/1.1 client for one fixed endpoint. Reject ambiguous
 * framing, compression, trailers and EOF-delimited replies. All error
 * paths discard response bytes. There is no replay of an uncertain POST. */
#include "http.h"
#include "secure.h"
#include "../lib/ulib.h"
#include "client_profile.h"

static struct input {
    uint8_t block[16384];
    unsigned at, end, metadata;
} in;
static char line[8193];

static int take(void) {
    if (in.at == in.end) {
        int n = secure_read(in.block, sizeof(in.block));
        if (n <= 0 || (unsigned)n > sizeof(in.block)) return -1;
        in.at = 0;
        in.end = (unsigned)n;
    }
    return in.block[in.at++];
}

static int get_line(void) {
    for (unsigned i = 0; i < sizeof(line); ++i) {
        if (++in.metadata > 65536) return 0;
        int c = take();
        if (c == '\r') {
            line[i] = 0;
            return take() == '\n';
        }
        if (c != '\t' && (c < 32 || c > 126)) return 0;
        line[i] = (char)c;
    }
    return 0;
}

static int data(uint8_t *out, unsigned n) {
    for (unsigned i = 0; i < n; ++i) {
        int c = take();
        if (c < 0) return 0;
        out[i] = (uint8_t)c;
    }
    return 1;
}

static int lower(int c) {
    return c >= 'A' && c <= 'Z' ? c + ('a' - 'A') : c;
}

static int equal(const char *s, const char *word) {
    while (*s && lower(*s) == *word) { ++s; ++word; }
    return !*s && !*word;
}

static int size_of(const char *s, unsigned radix, unsigned *result) {
    unsigned n = 0;
    if (!*s || strlen(s) > 10) return 0;
    for (; *s; ++s) {
        unsigned c = (unsigned)lower(*s);
        unsigned d = c >= '0' && c <= '9' ? c - '0'
                   : c >= 'a' && c <= 'f' ? c - 'a' + 10 : 16;
        if (d >= radix || n > (DIRECT_BODY_MAX - d) / radix) return 0;
        n = n * radix + d;
    }
    *result = n;
    return 1;
}

static unsigned chunks(uint8_t *out) {
    unsigned used = 0;
    for (unsigned i = 0; i < 8192; ++i) {
        unsigned n;
        if (!get_line() || !size_of(line, 16, &n) || n > DIRECT_BODY_MAX - used) return 0;
        if (!n) return get_line() && !*line ? used : 0;
        if (!data(out + used, n) || take() != '\r' || take() != '\n') return 0;
        used += n;
    }
    return 0;
}

static int name_char(char c) {
    return (lower(c) >= 'a' && lower(c) <= 'z') || (c >= '0' && c <= '9') ||
           strchr("!#$%&'*+-.^_`|~", c) != NULL;
}

static unsigned response(uint8_t *out) {
    int json = 0, counted = 0, chunked = 0, identity = 0;
    unsigned n = 0;
    if (!get_line() || strncmp(line, "HTTP/1.1 200 ", 13)) return 0;
    for (unsigned i = 0; ; ++i) {
        if (i >= 128 || !get_line()) return 0;
        if (!*line) break;
        char *value = strchr(line, ':');
        if (!value || value == line) return 0;
        for (char *p = line; p < value; ++p) if (!name_char(*p)) return 0;
        *value++ = 0;
        while (*value == ' ' || *value == '\t') ++value;
        char *tail = value + strlen(value);
        while (tail > value && (tail[-1] == ' ' || tail[-1] == '\t')) *--tail = 0;
        if (equal(line, "content-type")) {
            if (json || !(equal(value, "application/json") ||
                equal(value, "application/json; charset=utf-8") ||
                equal(value, "application/json;charset=utf-8"))) return 0;
            json = 1;
        } else if (equal(line, "content-length")) {
            if (counted || chunked || !size_of(value, 10, &n) || !n) return 0;
            counted = 1;
        } else if (equal(line, "transfer-encoding")) {
            if (counted || chunked || !equal(value, "chunked")) return 0;
            chunked = 1;
        } else if (equal(line, "content-encoding")) {
            if (identity || !equal(value, "identity")) return 0;
            identity = 1;
        } else if (equal(line, "trailer") || equal(line, "upgrade") || equal(line, "location")) {
            return 0;
        }
    }
    if (!json || (!chunked && !counted)) return 0;
    if (chunked) n = chunks(out);
    else if (!data(out, n)) return 0;
    return in.at == in.end ? n : 0;
}

unsigned post(const struct launch *access, const uint8_t *body, unsigned length, uint8_t *out) {
    if (!access->length || access->length > DIRECT_LIMIT || !length || length > DIRECT_BODY_MAX)
        return 0;
    char bytes[DIRECT_LIMIT + 384];
    struct buf request = BUF_INIT(bytes);
    unsigned n = 0;
    if (secure_start(access->mac) && secure_begin_turn()) {
        buf_str(&request, "POST /v1/responses HTTP/1.1\r\nHost: " PROVIDER_AUTHORITY
                "\r\nContent-Type: application/json\r\nAccept: application/json"
                "\r\nAccept-Encoding: identity\r\nConnection: close\r\nAuthorization: Bearer ");
        buf_put(&request, access->bytes, access->length);
        buf_str(&request, "\r\nContent-Length: ");
        buf_udec(&request, length);
        buf_str(&request, "\r\n\r\n");
        if (!request.overflow && secure_send(bytes, request.len) && secure_send(body, length))
            n = response(out);
    }
    erase(bytes, sizeof(bytes));
    erase(&in, sizeof(in));
    erase(line, sizeof(line));
    secure_finish();
    return n;
}
