/* A non-recursive grammar: one or two string-valued fields, in either order.
 * Only decoded, canonical absolute paths leave this module. */
#include "arguments.h"
#include "../common/core_text.h"
#include "../lib/ulib.h"

struct cursor { const uint8_t *p, *end; };

static void space(struct cursor *in) {
    while (in->p < in->end && is_reader_space((char)*in->p)) ++in->p;
}

static int take(struct cursor *in, unsigned expect) {
    if (in->p == in->end || *in->p != expect) return 0;
    ++in->p;
    return 1;
}

static int hex4(struct cursor *in, unsigned *out) {
    if (in->end - in->p < 4) return 0;
    unsigned value = 0;
    for (unsigned i = 0; i < 4; ++i) {
        unsigned c = *in->p++;
        value *= 16;
        if ('0' <= c && c <= '9') value += c - '0';
        else if ('a' <= c && c <= 'f') value += c - 'a' + 10;
        else if ('A' <= c && c <= 'F') value += c - 'A' + 10;
        else return 0;
    }
    *out = value;
    return 1;
}

/* 'out' has room for the entire input plus a terminator. Every escape
 * consumes at least as many input bytes as the number of bytes it emits. */
static int string(struct cursor *in, char *out) {
    space(in);
    if (!take(in, '"')) return 0;
    while (in->p < in->end) {
        unsigned c = *in->p++;
        if (c == '"') {
            *out = 0;
            space(in);
            return 1;
        }
        if (c < 32) return 0;
        if (c != '\\') {
            *out++ = (char)c;
            continue;
        }
        if (in->p == in->end) return 0;
        c = *in->p++;
        if (c == 'u') {
            if (!hex4(in, &c) || c == 0) return 0;
            if (c >= 0xd800 && c <= 0xdbff) {
                unsigned lo;
                if (!take(in, '\\') || !take(in, 'u') || !hex4(in, &lo) ||
                    lo < 0xdc00 || lo > 0xdfff) return 0;
                c = 0x10000 + 1024 * (c - 0xd800) + lo - 0xdc00;
            } else if (c >= 0xdc00 && c <= 0xdfff) return 0;
            if (c >= 0x10000) *out++ = (char)(0xf0 | (c >> 18));
            if (c >= 0x800) *out++ = (char)((c < 0x10000 ? 0xe0 : 0x80) | ((c >> 12) & 63));
            if (c >= 0x80) {
                *out++ = (char)((c < 0x800 ? 0xc0 : 0x80) | ((c >> 6) & 63));
                c = 0x80 | (c & 63);
            }
        } else if (c == 'b') c = '\b';
        else if (c == 'f') c = '\f';
        else if (c == 'n') c = '\n';
        else if (c == 'r') c = '\r';
        else if (c == 't') c = '\t';
        else if (c != '"' && c != '/' && c != '\\') return 0;
        *out++ = (char)c;
    }
    return 0;
}

static int path(const char *s, char *dest, int allow_root) {
    if (!*s || strlen(s) >= MAX_PATH_LEN) return 0;
    /* A relative path can grow by at most "/work/". Check the final
     * byte length separately after removing redundant components. */
    char result[MAX_PATH_LEN + 6] = "/work";
    size_t used = *s == '/' ? 0 : 5;
    while (*s) {
        if (*s == '/') { ++s; continue; }
        const char *start = s;
        while (*s && *s != '/') ++s;
        size_t n = s - start;
        if (n == 1 && *start == '.') continue;
        if (n == 2 && start[0] == '.' && start[1] == '.') {
            if (used <= 5) return 0;
            while (result[--used] != '/') {}
            continue;
        }
        if (n > 60 || used + 1 + n >= sizeof(result)) return 0;
        if (!used && (n != 4 || memcmp(start, "work", 4))) return 0;
        result[used++] = '/';
        memcpy(result + used, start, n);
        used += n;
    }
    if (!used || (used == 5 && !allow_root) || used >= MAX_PATH_LEN) return 0;
    memcpy(dest, result, used);
    dest[used] = 0;
    return 1;
}

int tool_args(unsigned tag, const uint8_t *raw, unsigned n,
              char *first, char *second, char *value) {
    if (tag >= CORE_MESSAGE || !n || n > CORE_ARGS_MAX || !text(raw, n)) return 0;
    struct cursor in = {raw, raw + n};
    static char temp[CORE_ARGS_MAX + 1];
    first[0] = second[0] = value[0] = 0;
    unsigned want = tag == 2 || tag == 4 || tag == 5 ? 3 : 1;
    unsigned seen = 0;
    space(&in);
    if (!take(&in, '{')) return 0;
    while (seen != want) {
        if (seen && !take(&in, ',')) return 0;
        if (!string(&in, temp) || !take(&in, ':')) return 0;
        unsigned bit;
        if (!strcmp(temp, tag == 5 ? "from" : "path")) bit = 1;
        else if ((tag == 2 && !strcmp(temp, "content")) ||
                 (tag == 4 && !strcmp(temp, "mode")) ||
                 (tag == 5 && !strcmp(temp, "to"))) bit = 2;
        else return 0;
        if (seen & bit) return 0;
        seen |= bit;
        if (bit == 2 && tag != 5) {
            if (!string(&in, value)) return 0;
        } else if (!string(&in, temp) || !path(temp, bit == 1 ? first : second, tag == 0))
            return 0;
    }
    if (!take(&in, '}')) return 0;
    space(&in);
    return in.p == in.end;
}
