/* Keep two histories. The controller sees only the tool calls and final answer. The
 * provider sees its approved output items in order, including reasoning,
 * followed by one string-valued output per outstanding local call. */
#include "history.h"
#include "http.h"
#include "decoder/response.h"
#include "../common/core_text.h"
#include "../lib/ulib.h"
#include "policy.h"

#define TOOL_NAME(i, name, keys) [i] = #name,
static const char *const tools[] = { CORE_TOOLS(TOOL_NAME) };
#undef TOOL_NAME
_Static_assert(sizeof(tools) / sizeof(tools[0]) == CORE_MESSAGE, "tool schema");

static uint8_t projection[CORE_REQUEST_MAX], provider[DIRECT_BODY_MAX], batch[CORE_REPLY_MAX];
static unsigned prefix, used, seen;
static enum { FIRST, AWAITING, CONTINUE, DONE, STOP } state;
static struct id { uint8_t length, bytes[CORE_ID_MAX]; } ids[CORE_CALL_CAPACITY];
static struct action { unsigned tag, id, offset, length; } pending[CORE_ITEMS_MAX];

struct cursor { const uint8_t *p; unsigned n; };

static int eat(struct cursor *c, const void *s, unsigned n) {
    if (n > c->n || memcmp(c->p, s, n)) return 0;
    c->p += n;
    c->n -= n;
    return 1;
}

#define LIT(c, s) eat(c, s, sizeof(s) - 1)
static int hex(uint8_t b) {
    return b >= '0' && b <= '9' ? b - '0' : b >= 'a' && b <= 'f' ? b - 'a' + 10 : -1;
}

/* Input is valid UTF-8. Only accept the controller's canonical quoting.
 * Its controls become \u0001 ... \u001f. No alternate spellings. */
static int string_field(struct cursor *c, unsigned limit, int empty) {
    unsigned length = 0;
    if (!LIT(c, "\"")) return 0;
    while (c->n) {
        uint8_t b = *c->p++;
        --c->n;
        if (b == '"') return empty || length != 0;
        if (b < 32 || ++length > limit) return 0;
        if (b != '\\') continue;
        if (LIT(c, "\\") || LIT(c, "\"")) continue;
        if (!LIT(c, "u00") || c->n < 2) return 0;
        int hi = hex(c->p[0]), lo = hex(c->p[1]);
        if (hi < 0 || hi > 1 || lo < 0 || !(hi | lo)) return 0;
        c->p += 2;
        c->n -= 2;
    }
    return 0;
}

/* The next request must reproduce the model-supplied bytes exactly. */
static int quoted(struct cursor *c, const uint8_t *s, unsigned n) {
    static const char digits[] = "0123456789abcdef";
    if (!LIT(c, "\"")) return 0;
    for (unsigned i = 0; i < n; ++i) {
        uint8_t b = s[i];
        if (b < 32) {
            uint8_t x[] = {'\\','u','0','0',digits[b >> 4],digits[b & 15]};
            if (!eat(c, x, sizeof(x))) return 0;
        } else {
            if ((b == '\\' || b == '"') && !LIT(c, "\\")) return 0;
            if (!eat(c, &b, 1)) return 0;
        }
    }
    return LIT(c, "\"");
}

static int extend(const uint8_t *p, unsigned n) {
    if (n > sizeof(provider) - used) return 0;
    memcpy(provider + used, p, n);
    used += n;
    return 1;
}

static int match(struct cursor *c, const struct action *item) {
    const uint8_t *bytes = batch + item->offset;
    if (item->tag == CORE_MESSAGE)
        return LIT(c, ",{\"type\":\"message\",\"role\":\"assistant\",\"content\":[{\"type\":\"output_text\",\"text\":")
            && quoted(c, bytes, item->length) && LIT(c, "}]}");
    const struct id *id = &ids[item->id];
    const char *name = tools[item->tag];
    if (!(LIT(c, ",{\"type\":\"function_call\",\"call_id\":")
        && quoted(c, id->bytes, id->length) && LIT(c, ",\"name\":\"")
        && eat(c, name, (unsigned)strlen(name)) && LIT(c, "\",\"arguments\":")
        && quoted(c, bytes, item->length) && LIT(c, "}"))) return 0;
    const uint8_t *start = c->p;
    if (!(LIT(c, ",{\"type\":\"function_call_output\",\"call_id\":")
        && quoted(c, id->bytes, id->length) && LIT(c, ",\"output\":")
        && string_field(c, CORE_RESULT_MAX, 1) && LIT(c, "}"))) return 0;
    return extend(start, (unsigned)(c->p - start));
}

struct body admit(const uint8_t *input, unsigned length) {
    int first = state == FIRST;
    int accepting = first || state == CONTINUE;
    state = STOP;
    if (!accepting || !length || length > CORE_REQUEST_MAX ||
        !text(input, length)) return (struct body){0};
    struct cursor c = {input, length};
    if (first) {
        if (!LIT(&c, initial_head) || !string_field(&c, CORE_REQUEST_MAX, 0) || !LIT(&c, "}]}"))
            return (struct body){0};
    } else {
        if (!eat(&c, projection, prefix)) return (struct body){0};
        for (unsigned i = 0; i < batch[0]; ++i)
            if (!match(&c, pending + i)) return (struct body){0};
    }
    prefix = length - c.n;
    if (!LIT(&c, controller_end) || c.n || (first && !extend(input, prefix)) ||
        sizeof(provider_end) - 1 > sizeof(provider) - used) return (struct body){0};
    memcpy(projection, input, prefix);
    memcpy(provider + used, provider_end, sizeof(provider_end) - 1);
    state = AWAITING;
    return (struct body){provider, used + sizeof(provider_end) - 1};
}

static int remember(struct action *item, unsigned n, const uint8_t *id) {
    if (!n || n > CORE_ID_MAX || seen == CORE_CALL_CAPACITY) return 0;
    for (unsigned i = 0; i < seen; ++i)
        if (n == ids[i].length && !memcmp(id, ids[i].bytes, n)) return 0;
    for (unsigned i = 0; i < n; ++i) {
        uint8_t x = id[i];
        if (!((x >= 'a' && x <= 'z') || (x >= 'A' && x <= 'Z') ||
            (x >= '0' && x <= '9') || x == '_' || x == '-')) return 0;
    }
    ids[seen].length = (uint8_t)n;
    memcpy(ids[seen].bytes, id, n);
    item->id = seen++;
    return 1;
}

struct body deliver(const uint8_t *response, unsigned length) {
    int expected = state == AWAITING;
    state = STOP;
    if (!expected || !length || length > DIRECT_BODY_MAX) return (struct body){0};
    unsigned n = direct_response(response, length, SERVICE_MODEL, batch);
    if (!n || n > sizeof(batch) || !batch[0] || batch[0] > CORE_ITEMS_MAX) return (struct body){0};
    unsigned pos = 1, calls = 0;
    for (unsigned i = 0; i < batch[0]; ++i) {
        if (pos == n) return (struct body){0};
        struct action *it = pending + i;
        it->tag = batch[pos++];
        if (it->tag > CORE_MESSAGE) return (struct body){0};
        if (it->tag < CORE_MESSAGE) {
            if (pos == n) return (struct body){0};
            unsigned width = batch[pos++];
            if (width > n - pos || !remember(it, width, batch + pos)) return (struct body){0};
            pos += width;
            ++calls;
        }
        if (n - pos < 4) return (struct body){0};
        unsigned size = 0;
        for (unsigned b = 0; b < 4; ++b) size |= (unsigned)batch[pos+b] << (8*b);
        pos += 4;
        if (!size || size > n - pos || (it->tag < CORE_MESSAGE && size > CORE_ARGS_MAX) ||
            !text(batch + pos, size)) return (struct body){0};
        it->offset = pos;
        it->length = size;
        pos += size;
    }
    if (pos != n) return (struct body){0};
    /* A command batch must have registered at least one ID. */
    if (calls && !seen) return (struct body){0};
    if (calls) {
        if (used >= sizeof(provider)) return (struct body){0};
        provider[used++] = ',';
        unsigned room = sizeof(provider) - used;
        unsigned added = direct_history(response, length, provider + used, room);
        if (!added || added > room) return (struct body){0};
        used += added;
        state = CONTINUE;
    } else state = DONE;
    return (struct body){batch, n};
}

int finished(void) { return state == DONE; }
