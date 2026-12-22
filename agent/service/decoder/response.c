/* Whole-document admission, then projection, then serialization. No action
 * is inferred from a string or from a subtree of provider metadata. */
#include "response.h"
#include "../../common/core_text.h"
#include "../../common/core_wire.h"
#include "../../lib/ulib.h"

/* Extra resource limits: count every JSON value (including the root),
 * bound the duplicate-name scan in each object and cap decimal integers
 * at 4,300 digits, Python's default conversion limit. Never convert to FP. */
enum { MAX_VALUES = 65536, MAX_MEMBERS = 128, MAX_OUTPUT = 128,
       MAX_DIGITS = 4300, DEPTH = 64 };
enum kind { ABSENT, OBJECT, ARRAY, STRING, NIL, NATURAL, NUMBER, BOOL_FALSE, BOOL_TRUE };

/* Preorder, with index 0 reserved for missing fields. next skips the
 * whole subtree. key and string offsets refer to decoded. Objects
 * retain their complete raw [start,end) span for private history. */
static struct value {
    enum kind kind;
    unsigned next, key, start, end;
} values[MAX_VALUES + 1];
static char decoded[4 * CORE_REPLY_MAX];

struct cursor {
    const uint8_t *raw, *p, *end;
};

static void space(struct cursor *in) {
    while (in->p < in->end && is_reader_space((char)*in->p)) ++in->p;
}

static int take(struct cursor *in, unsigned c) {
    if (in->p == in->end || *in->p != c) return 0;
    ++in->p;
    return 1;
}

static int hex4(struct cursor *in, unsigned *out) {
    if (in->end - in->p < 4) return 0;
    unsigned u = 0;
    for (unsigned i = 0; i < 4; ++i) {
        unsigned c = *in->p++;
        u *= 16;
        if (c >= '0' && c <= '9') u += c - '0';
        else if (c >= 'a' && c <= 'f') u += c - 'a' + 10;
        else if (c >= 'A' && c <= 'F') u += c - 'A' + 10;
        else return 0;
    }
    *out = u;
    return 1;
}

/* Raw UTF-8 has already passed text(). Reserve the raw token's own span
 * in decoded. Each escape shrinks, and the closing quote pays for NUL. */
static int quoted(struct cursor *in, unsigned *offset) {
    if (!take(in, '"')) return 0;
    *offset = (unsigned)(in->p - in->raw);
    char *dst = decoded + *offset;
    while (in->p < in->end) {
        unsigned c = *in->p++;
        if (c == '"') {
            *dst = 0;
            return 1;
        }
        if (c < 32) return 0;
        if (c == '\\') {
            if (in->p == in->end) return 0;
            c = *in->p++;
            if (c == 'u') {
                if (!hex4(in, &c) || !c) return 0;
                if (c >= 0xd800 && c <= 0xdbff) {
                    unsigned lo;
                    if (!take(in, '\\') || !take(in, 'u') || !hex4(in, &lo) ||
                        lo < 0xdc00 || lo > 0xdfff) return 0;
                    c = 0x10000 + 1024 * (c - 0xd800) + lo - 0xdc00;
                } else if (c >= 0xdc00 && c <= 0xdfff) return 0;
                if (c >= 0x10000) *dst++ = (char)(0xf0 | (c >> 18));
                if (c >= 0x800) *dst++ = (char)((c < 0x10000 ? 0xe0 : 0x80) | ((c >> 12) & 63));
                if (c >= 0x80) {
                    *dst++ = (char)((c < 0x800 ? 0xc0 : 0x80) | ((c >> 6) & 63));
                    c = 0x80 | (c & 63);
                }
            } else if (c == 'n') c = '\n';
            else if (c == 'r') c = '\r';
            else if (c == 't') c = '\t';
            else if (c == 'b') c = '\b';
            else if (c == 'f') c = '\f';
            else if (c != '"' && c != '/' && c != '\\') return 0;
        }
        *dst++ = (char)c;
    }
    return 0;
}

static unsigned digits(struct cursor *in) {
    const uint8_t *start = in->p;
    while (in->p < in->end && *in->p >= '0' && *in->p <= '9') ++in->p;
    return (unsigned)(in->p - start);
}

static enum kind number(struct cursor *in) {
    int negative = take(in, '-');
    int zero = take(in, '0');
    unsigned n = zero ? 1 : digits(in);
    if (!n) return ABSENT;
    int fraction = take(in, '.');
    if (fraction && !digits(in)) return ABSENT;
    if (take(in, 'e') || take(in, 'E')) {
        if (!take(in, '-')) take(in, '+');
        return digits(in) ? NUMBER : ABSENT;
    }
    if (fraction) return NUMBER;
    if (n > MAX_DIGITS) return ABSENT;
    return negative && !zero ? NUMBER : NATURAL;  /* latency_ms accepts -0 */
}

static enum kind atom(struct cursor *in, unsigned *str) {
    if (in->p == in->end) return ABSENT;
    unsigned c = *in->p;
    if (c == '"') return quoted(in, str) ? STRING : ABSENT;
    if (take(in, '{')) return OBJECT;
    if (take(in, '[')) return ARRAY;
    if (c != 'n' && c != 't' && c != 'f') return number(in);
    const char *word = c == 'n' ? "null" : c == 't' ? "true" : "false";
    while (*word) if (!take(in, (unsigned)*word++)) return ABSENT;
    return c == 'n' ? NIL : c == 't' ? BOOL_TRUE : BOOL_FALSE;
}

static int member(struct cursor *in, unsigned parent, unsigned index) {
    unsigned key;
    if (!quoted(in, &key)) return 0;
    unsigned seen = 0;
    for (unsigned i = parent + 1; i < index; i = values[i].next) {
        if (++seen >= MAX_MEMBERS || !strcmp(decoded + key, decoded + values[i].key)) return 0;
    }
    values[index].key = key;
    space(in);
    if (!take(in, ':')) return 0;
    space(in);
    return 1;
}

/* Every loop iteration starts a required value. Only a fresh container
 * can close empty. A comma always requires another member or element. */
static int document(struct cursor *in) {
    unsigned stack[DEPTH], depth = 0, next = 1;
    for (;;) {
        if (depth == DEPTH || next > MAX_VALUES) return 0;
        space(in);
        unsigned i = next++;
        if (depth && values[stack[depth - 1]].kind == OBJECT &&
            !member(in, stack[depth - 1], i)) return 0;
        values[i].start = (unsigned)(in->p - in->raw);
        enum kind kind = atom(in, &values[i].start);
        if (kind == ABSENT) return 0;
        values[i].kind = kind;
        space(in);
        if ((kind == OBJECT || kind == ARRAY) && !take(in, kind == OBJECT ? '}' : ']')) {
            stack[depth++] = i;
            continue;
        }
        values[i].next = next;
        values[i].end = (unsigned)(in->p - in->raw);
        while (depth) {
            space(in);
            if (take(in, ',')) break;
            i = stack[--depth];
            if (!take(in, values[i].kind == OBJECT ? '}' : ']')) return 0;
            values[i].next = next;
            values[i].end = (unsigned)(in->p - in->raw);
        }
        if (!depth) {
            space(in);
            return in->p == in->end;
        }
    }
}

/* The schema only applies at the levels explicitly unpacked below. */
enum field {
    STATUS, OUTPUT, ERROR, INCOMPLETE, OBJECT_NAME, ID, MODEL, USAGE, LATENCY,
    TYPE, ROLE, CONTENT, SUMMARY, ENCRYPTED, CALL_ID, NAME, ARGUMENTS,
    TEXT, ANNOTATIONS, LOGPROBS, FIELD_COUNT
};
static const char keys[FIELD_COUNT][20] = {
    [STATUS] = "status", [OUTPUT] = "output", [ERROR] = "error",
    [INCOMPLETE] = "incomplete_details", [OBJECT_NAME] = "object", [ID] = "id",
    [MODEL] = "model", [USAGE] = "usage", [LATENCY] = "latency_ms",
    [TYPE] = "type", [ROLE] = "role", [CONTENT] = "content", [SUMMARY] = "summary",
    [ENCRYPTED] = "encrypted_content", [CALL_ID] = "call_id", [NAME] = "name",
    [ARGUMENTS] = "arguments", [TEXT] = "text", [ANNOTATIONS] = "annotations",
    [LOGPROBS] = "logprobs"
};

#define BIT(k) (1u << (k))
_Static_assert(FIELD_COUNT <= 32, "field mask");
typedef unsigned fields[FIELD_COUNT];

/* Only the envelope admits these additional response settings. Check
 * their outer types and discard them. All nested values have already
 * passed the complete document reader, including decoded key uniqueness. */
static int metadata(unsigned i) {
    static const struct {
        char name[24];
        unsigned kinds;
    } extra[] = {
        {"created_at", BIT(NATURAL)}, {"completed_at", BIT(NATURAL) | BIT(NIL)},
        {"store", BIT(BOOL_FALSE)}, {"background", BIT(BOOL_FALSE) | BIT(BOOL_TRUE) | BIT(NIL)},
        {"parallel_tool_calls", BIT(BOOL_FALSE) | BIT(BOOL_TRUE)}, {"billing", BIT(OBJECT)},
        {"conversation", BIT(OBJECT) | BIT(NIL)}, {"metadata", BIT(OBJECT) | BIT(NIL)},
        {"instructions", BIT(STRING) | BIT(ARRAY) | BIT(NIL)},
        {"max_output_tokens", BIT(NATURAL) | BIT(NIL)},
        {"max_tool_calls", BIT(NATURAL) | BIT(NIL)},
        {"previous_response_id", BIT(STRING) | BIT(NIL)},
        {"prompt", BIT(OBJECT) | BIT(NIL)}, {"prompt_cache_key", BIT(STRING) | BIT(NIL)},
        {"prompt_cache_retention", BIT(STRING) | BIT(NIL)},
        {"reasoning", BIT(OBJECT) | BIT(NIL)}, {"safety_identifier", BIT(STRING) | BIT(NIL)},
        {"service_tier", BIT(STRING) | BIT(NIL)}, {"text", BIT(OBJECT)},
        {"temperature", BIT(NATURAL) | BIT(NUMBER) | BIT(NIL)},
        {"tool_choice", BIT(STRING) | BIT(OBJECT)}, {"top_logprobs", BIT(NATURAL) | BIT(NIL)},
        {"top_p", BIT(NATURAL) | BIT(NUMBER) | BIT(NIL)}, {"truncation", BIT(STRING) | BIT(NIL)},
        {"user", BIT(STRING) | BIT(NIL)}
    };
    const char *name = decoded + values[i].key;
    if (!strcmp(name, "tools")) {
        if (values[i].kind != ARRAY) return 0;
        for (unsigned j = i + 1; j < values[i].next; j = values[j].next)
            if (values[j].kind != OBJECT) return 0;
        return 1;
    }
    for (unsigned k = 0; k < sizeof(extra) / sizeof(*extra); ++k)
        if (!strcmp(name, extra[k].name)) return (extra[k].kinds & BIT(values[i].kind)) != 0;
    return 0;
}

/* Return the present keys. No schema here accepts an empty object. */
static unsigned unpack(unsigned obj, fields f) {
    if (values[obj].kind != OBJECT) return 0;
    memset(f, 0, sizeof(fields));
    unsigned mask = 0;
    for (unsigned i = obj + 1; i < values[obj].next; i = values[i].next) {
        unsigned k = 0;
        while (k < FIELD_COUNT && strcmp(decoded + values[i].key, keys[k])) ++k;
        if (obj == 1 && (k == FIELD_COUNT || k == TEXT)) {
            if (!metadata(i)) return 0;
            continue;
        }
        if (k == FIELD_COUNT) return 0;
        f[k] = i;
        mask |= BIT(k);
    }
    return mask;
}

static const char *string(unsigned i) {
    return decoded + values[i].start;
}

static int same(unsigned i, const char *s) {
    return values[i].kind == STRING && !strcmp(string(i), s);
}

static int label(unsigned i, unsigned max, int empty) {
    return values[i].kind == STRING && (empty || *string(i)) && strlen(string(i)) <= max;
}

/* One namespace per reply. The service checks earlier turns separately. */
static unsigned identifiers[1 + MAX_OUTPUT + CORE_ITEMS_MAX], id_count;

static int remember(unsigned id) {
    if (!id) return 1;
    if (!label(id, CORE_REPLY_MAX, 0) || id_count == sizeof(identifiers) / sizeof(*identifiers))
        return 0;
    for (unsigned i = 0; i < id_count; ++i)
        if (!strcmp(string(id), string(identifiers[i]))) return 0;
    identifiers[id_count++] = id;
    return 1;
}

static unsigned output(const char *model) {
    fields f;
    unsigned mask = unpack(1, f);
    unsigned allowed = BIT(STATUS) | BIT(OUTPUT) | BIT(ERROR) | BIT(INCOMPLETE) |
        BIT(OBJECT_NAME) | BIT(ID) | BIT(MODEL) | BIT(USAGE) | BIT(LATENCY);
    if (!mask || (mask & ~allowed) || !same(f[STATUS], "completed") ||
        values[f[OUTPUT]].kind != ARRAY ||
        (f[ERROR] && values[f[ERROR]].kind != NIL) ||
        (f[INCOMPLETE] && values[f[INCOMPLETE]].kind != NIL) ||
        (f[OBJECT_NAME] && !same(f[OBJECT_NAME], "response")) ||
        !remember(f[ID]) ||
        (f[MODEL] && (!label(f[MODEL], CORE_REPLY_MAX, 0) || !same(f[MODEL], model))) ||
        (f[USAGE] && values[f[USAGE]].kind != OBJECT) ||
        (f[LATENCY] && values[f[LATENCY]].kind != NATURAL)) return 0;
    return f[OUTPUT];
}

static int absent_or_empty(unsigned a) {
    return !a || (values[a].kind == ARRAY && a + 1 == values[a].next);
}

/* Stage references only. No output writes until all items and their
 * aggregate size have passed, even if the final item is malformed. */
struct record {
    unsigned tag, id, data, id_len, len;
};
struct batch {
    unsigned count, size;
    struct record records[CORE_ITEMS_MAX];
};
_Static_assert(CORE_ITEMS_MAX <= 255 && CORE_ID_MAX <= 255 && CORE_HEADER == 5, "wire widths");

static int add(struct batch *b, unsigned tag, unsigned id, unsigned data) {
    if (b->count == CORE_ITEMS_MAX) return 0;
    unsigned n = (unsigned)strlen(string(data));
    unsigned m = id ? (unsigned)strlen(string(id)) : 0;
    unsigned size = CORE_HEADER + n + (id ? 1 + m : 0);
    if (size > CORE_REPLY_MAX - b->size) return 0;
    b->records[b->count++] = (struct record){tag, id, data, m, n};
    b->size += size;
    return 1;
}

static int call(struct batch *b, unsigned id, unsigned name, unsigned args) {
    if (!label(id, CORE_ID_MAX, 0) || !label(args, CORE_ARGS_MAX, 0)) return 0;
    for (const char *p = string(id); *p; ++p) {
        unsigned c = (unsigned char)*p;
        if (!(c >= 'A' && c <= 'Z') && !(c >= 'a' && c <= 'z') &&
            !(c >= '0' && c <= '9') && c != '_' && c != '-') return 0;
    }
    if (!remember(id)) return 0;
#define TOOL(tag, tool, keys) if (same(name, #tool)) return add(b, tag, id, args);
    CORE_TOOLS(TOOL)
#undef TOOL
    return 0;
}

/* Reasoning parts use a null batch. Their text may be empty, and only
 * output_text parts admit empty annotations and logprobs. */
static int parts(unsigned a, const char *type, struct batch *b) {
    if (!a) return !b;
    if (values[a].kind != ARRAY || (b && a + 1 == values[a].next)) return 0;
    unsigned allowed = BIT(TYPE) | BIT(TEXT);
    if (b) allowed |= BIT(ANNOTATIONS) | BIT(LOGPROBS);
    for (unsigned i = a + 1; i < values[a].next; i = values[i].next) {
        fields f;
        unsigned mask = unpack(i, f);
        if (!mask || (mask & ~allowed) || !same(f[TYPE], type) ||
            !label(f[TEXT], CORE_REPLY_MAX, !b)) return 0;
        if (b && (!absent_or_empty(f[ANNOTATIONS]) || !absent_or_empty(f[LOGPROBS]) ||
                  !add(b, CORE_MESSAGE, 0, f[TEXT]))) return 0;
    }
    return 1;
}

static int item(struct batch *b, unsigned i) {
    fields f;
    unsigned mask = unpack(i, f);
    if (!mask || (f[STATUS] && !same(f[STATUS], "completed")) ||
        !remember(f[ID])) return 0;
    mask &= ~(BIT(TYPE) | BIT(STATUS) | BIT(ID));
    if (same(f[TYPE], "function_call"))
        return mask == (BIT(CALL_ID) | BIT(NAME) | BIT(ARGUMENTS)) &&
            call(b, f[CALL_ID], f[NAME], f[ARGUMENTS]);
    if (same(f[TYPE], "message"))
        return mask == (BIT(ROLE) | BIT(CONTENT)) && same(f[ROLE], "assistant") &&
            parts(f[CONTENT], "output_text", b);
    if (same(f[TYPE], "reasoning"))
        return !(mask & ~(BIT(SUMMARY) | BIT(CONTENT) | BIT(ENCRYPTED))) &&
            parts(f[SUMMARY], "summary_text", 0) && parts(f[CONTENT], "reasoning_text", 0) &&
            label(f[ENCRYPTED], CORE_REPLY_MAX, 0);
    return 0;
}

static void serialize(const struct batch *b, uint8_t *out) {
    *out++ = (uint8_t)b->count;
    for (unsigned i = 0; i < b->count; ++i) {
        const struct record *r = &b->records[i];
        *out++ = (uint8_t)r->tag;
        if (r->id) {
            *out++ = (uint8_t)r->id_len;
            memcpy(out, string(r->id), r->id_len);
            out += r->id_len;
        }
        for (unsigned j = 0; j < 4; ++j) *out++ = (uint8_t)(r->len >> (8 * j));
        memcpy(out, string(r->data), r->len);
        out += r->len;
    }
}

/* After projection no decoded strings are needed. Reuse the same storage
 * to bind direct_history to the exact bytes that passed admission. */
static unsigned admitted, history_array, history_size;

unsigned direct_response(const uint8_t *raw, unsigned length, const char *model, uint8_t *out) {
    admitted = id_count = 0;
    if (!raw || !model || !out || !length || length > sizeof(decoded) || !text(raw, length)) return 0;
    struct cursor in = {raw, raw, raw + length};
    if (!document(&in)) return 0;
    unsigned a = output(model);
    if (!a) return 0;
    struct batch batch = {.size = 1};
    unsigned count = 0, size = 0;
    for (unsigned i = a + 1; i < values[a].next; i = values[i].next) {
        if (++count > MAX_OUTPUT || !item(&batch, i)) return 0;
        /* Disjoint spans separated by at least a comma, so size <= length. */
        size += (count > 1) + values[i].end - values[i].start;
    }
    if (!batch.count) return 0;
    serialize(&batch, out);
    memcpy(decoded, raw, length);
    history_array = a;
    history_size = size;
    admitted = length;
    return batch.size;
}

unsigned direct_history(const uint8_t *raw, unsigned length, uint8_t *out, unsigned cap) {
    if (!admitted || !raw || !out || length != admitted || history_size > cap ||
        memcmp(decoded, raw, length)) return 0;
    unsigned first = history_array + 1;
    for (unsigned i = first; i < values[history_array].next; i = values[i].next) {
        if (i != first) *out++ = ',';
        unsigned n = values[i].end - values[i].start;
        memcpy(out, decoded + values[i].start, n);
        out += n;
    }
    return history_size;
}
