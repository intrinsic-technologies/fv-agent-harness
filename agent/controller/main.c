/* One synchronous conversation. All offsets are byte counts, including UTF-8. */
#include <stdint.h>
#include "../common/core_wire.h"
#include "../common/core_text.h"
#include "core_config.h"
#include "../lib/sys.h"
_Static_assert(SYS_READ == 0 && SYS_WRITE == 1 && SYS_EXIT_GROUP == 25, "guest ABI");
_Static_assert(CORE_CHUNK <= MAX_IO_CHUNK, "guest pipe chunk");

_Static_assert(CORE_REQUEST_BUDGET >= CORE_HEADER, "request budget");
enum { DONE, BAD, IO, LIMIT, CONTINUE };

static uint8_t request[CORE_REQUEST_MAX], reply[CORE_REPLY_MAX];
static uint8_t result[CORE_RESULT_MAX] __attribute__((used));
static uint8_t header[CORE_HEADER];
static unsigned used;
static struct id { uint8_t n, bytes[CORE_ID_MAX]; } ids[CORE_CALL_CAPACITY];
static unsigned seen;
static struct item { unsigned tag, id, offset, n; } items[CORE_ITEMS_MAX];

/* Inline the strings so PIE compilation needs no writable pointer table. */
#define WIDTH(i, name, keys) char name[sizeof(#name)];
union name_width { CORE_TOOLS(WIDTH) };
#undef WIDTH
#define NAME(i, name, keys) [i] = {#name, sizeof(#name) - 1},
static const struct { char s[sizeof(union name_width)]; uint8_t n; } names[] = {CORE_TOOLS(NAME)};
#undef NAME
_Static_assert(sizeof(names) / sizeof(*names) == CORE_MESSAGE, "contiguous tool tags");

static uint32_t le32(const uint8_t *p) {
    return p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

__attribute__((noinline)) static int transfer(unsigned fd, uint8_t *p, unsigned left) {
    while (left) {
        unsigned count = left < CORE_CHUNK ? left : CORE_CHUNK;
        long n = fd == CORE_REQUEST_FD || fd == CORE_COMMAND_FD
               ? k_write(fd, p, count) : k_read(fd, p, count);
        if (n <= 0 || n > count) return IO;
        p += n;
        left -= (unsigned)n;
    }
    return DONE;
}

static int send_frame(unsigned fd, unsigned tag, uint8_t *p, unsigned n) {
    uint8_t *start;
    if (fd == CORE_REQUEST_FD) {
        /* Keep the address in the register used by the verified framing loop. */
        start = header;
        __asm__ volatile("movb %2, (%0)" : "+r"(start), "=m"(header[0])
                         : "i"(CORE_REQUEST));
    } else {
        start = header;
        header[0] = (uint8_t)tag;
    }
    for (unsigned i = 0; i < 4; ++i) start[1 + i] = (uint8_t)(n >> (8 * i));
    if (transfer(fd, start, sizeof(header))) return IO;
    return transfer(fd, p, n);
}

static int receive(unsigned fd, unsigned *n) {
    if (transfer(fd, header, sizeof(header))) return IO;
    *n = le32(header + 1);
    if (fd == CORE_REPLY_FD) {
        if (header[0] == CORE_NET_FAILURE && !*n) return IO;
        if (header[0] != CORE_REPLY || !*n || *n > sizeof(reply)) return BAD;
        return transfer(fd, reply, *n);
    }
    if ((header[0] != CORE_SUCCESS && header[0] != CORE_ERROR) || *n > sizeof(result)) return BAD;
    return transfer(fd, result, *n);
}

static int remember(const uint8_t *p, unsigned n) {
    if (seen >= sizeof(ids) / sizeof(*ids)) return 0;
    for (unsigned i = 0; i < seen; ++i) {
        if (ids[i].n != n) continue;
        unsigned j = 0;
        while (j < n && p[j] == ids[i].bytes[j]) ++j;
        if (j == n) return 0;
    }
    for (unsigned j = 0; j < n; ++j) {
        unsigned c = p[j];
        if (!(c >= 'A' && c <= 'Z') && !(c >= 'a' && c <= 'z') &&
            !(c >= '0' && c <= '9') && c != '_' && c != '-') return 0;
        ids[seen].bytes[j] = (uint8_t)c;
    }
    ids[seen++].n = (uint8_t)n;
    return 1;
}

/* receive has established that the count byte exists. Never mutate the batch. */
__attribute__((noinline)) static int parse(unsigned size) {
    unsigned pos = 1, calls = 0;
    if (!reply[0] || reply[0] > CORE_ITEMS_MAX) return BAD;
    for (unsigned i = 0; i < reply[0]; ++i) {
        struct item *it = &items[i];
        if (pos == size) return BAD;
        it->tag = reply[pos++];
        if (it->tag > CORE_MESSAGE) return BAD;
        if (it->tag != CORE_MESSAGE) {
            if (pos == size) return BAD;
            unsigned n = reply[pos++];
            it->id = seen;
            if (!n || n > CORE_ID_MAX || n > size - pos || !remember(reply + pos, n)) return BAD;
            pos += n;
            ++calls;
        }
        if (size - pos < 4) return BAD;
        it->n = le32(reply + pos);
        pos += 4;
        it->offset = pos;
        if (!it->n || it->n > size - pos || (it->tag != CORE_MESSAGE && it->n > CORE_ARGS_MAX)
            || !text(reply + pos, it->n)) return BAD;
        pos += it->n;
    }
    if (pos != size) return BAD;
    return calls ? CONTINUE : DONE;
}

/* A null source reserves space without copying. Preflight uses the unused tail
 * of request as scratch, then rewinds to the previous end of history. */
__attribute__((noinline)) static int append(const void *src, unsigned n) {
    const uint8_t *p = src;
    if (n > sizeof(request) - used) return 0;
    if (p) for (unsigned i = 0; i < n; ++i) request[used + i] = p[i];
    used += n;
    return 1;
}

#define LIT(s) append(s, sizeof(s) - 1)
static int escape(const uint8_t *p, unsigned n) {
    static const char hex[] = "0123456789abcdef";
    for (unsigned i = 0; i < n; ++i) {
        unsigned c = p[i];
        if (c < 32) {
            char token[] = {'\\', 'u', '0', '0', hex[c >> 4], hex[c & 15]};
            if (!append(token, sizeof(token))) return 0;
        } else {
            if ((c == '"' || c == '\\') && !LIT("\\")) return 0;
            if (!append(p + i, 1)) return 0;
        }
    }
    return 1;
}

static int record(const struct item *it, int reserve, unsigned count) {
    const uint8_t *p = reply + it->offset;
    if (it->tag == CORE_MESSAGE)
        return LIT(",{\"type\":\"message\",\"role\":\"assistant\",\"content\":[{\"type\":\"output_text\",\"text\":\"")
            && escape(p, it->n) && LIT("\"}]}");
    const struct id *id = &ids[it->id];
    return LIT(",{\"type\":\"function_call\",\"call_id\":\"") && append(id->bytes, id->n)
        && LIT("\",\"name\":\"") && append(names[it->tag].s, names[it->tag].n)
        && LIT("\",\"arguments\":\"") && escape(p, it->n)
        && LIT("\"},{\"type\":\"function_call_output\",\"call_id\":\"") && append(id->bytes, id->n)
        && LIT("\",\"output\":\"")
        && (reserve ? append(0, 6 * CORE_RESULT_MAX) : escape(result, count)) && LIT("\"}");
}

int main(void) {
    used = seen = 0;
    if (!LIT(core_initial)) return LIMIT;
    /* Reserve the header before each iteration. Charge the complete body
     * before the first write, so partial transfers also fit the budget. */
    for (unsigned left = CORE_REQUEST_BUDGET - CORE_HEADER; ; left -= CORE_HEADER) {
        unsigned end = used, size;
        if (!LIT(core_suffix)) return LIMIT;
        __asm__ goto("subl %1, %0; jb %l[exhausted]"
                     : "+r"(left) : "r"(used) : "cc" : exhausted);
        if (send_frame(CORE_REQUEST_FD, CORE_REQUEST, request, used)) return IO;
        used = end;
        int rc = receive(CORE_REPLY_FD, &size);
        if (rc) return rc;
        rc = parse(size);
        if (rc == DONE || rc == BAD) return rc;
        if (left < CORE_HEADER) return LIMIT;
        for (unsigned i = 0; i < reply[0]; ++i)
            if (!record(&items[i], 1, 0)) return LIMIT;
        if (sizeof(core_suffix) - 1 > sizeof(request) - used) return LIMIT;
        used = end;
        for (unsigned i = 0; i < reply[0]; ++i) {
            const struct item *it = &items[i];
            unsigned n = 0;
            if (it->tag != CORE_MESSAGE) {
                if (send_frame(CORE_COMMAND_FD, it->tag, reply + it->offset, it->n)) return IO;
                rc = receive(CORE_RESULT_FD, &n);
                if (rc) return rc;
                if (!text(result, n)) return BAD;
            }
            if (!record(it, 0, n)) return LIMIT;
        }
    }
exhausted:
    return LIMIT;
}
