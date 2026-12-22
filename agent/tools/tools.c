/* Tools have a filesystem and can fork. Their children use a separate output
 * pipe and never inherit either endpoint of this process's control protocol. */
#include "arguments.h"
#include "../common/pipe.h"
#include "../common/core_text.h"
#include "effects.h"

_Static_assert(PROTO_MAX_ARGS == CORE_ARGS_MAX && PROTO_MAX_REPLY == CORE_RESULT_MAX,
               "tool transport limits");

__attribute__((noinline)) static int invoke(unsigned tag, const uint8_t *args, unsigned n) {
    static char value[CORE_ARGS_MAX + 1];
    if (!tool_args(tag, args, n, path_a, path_b, value)) {
        buf_str(&Rp, "tools: invalid arguments or path denied");
        return 0;
    }
    if (tag == 0) return t_list();
    if (tag == 1) return t_read();
    if (tag == 2) return write_content(value, (long)strlen(value));
    if (tag == 3) return t_stat();
    if (tag == 4) {
        size_t len = strlen(value);
        if (!len || len > 4 || (len == 4 && value[0] != '0')) {
            buf_str(&Rp, "mode must be between 0 and 0777");
            return 0;
        }
        return chmod_octal(value);
    }
    if (tag == 5) return t_rename();
    return t_run();
}

/* tools.ld puts .text.start first. Keep main at entry+32 after crt0 even
 * when the workspace object follows the parser and library at link time. */
__attribute__((section(".text.start"), aligned(16))) int main(void) {
    if (!install_files()) return 1;
    static uint8_t args[CORE_ARGS_MAX];
    for (;;) {
        uint8_t h[CORE_HEADER];
        int rc = move_bytes(0, h, CORE_HEADER);
        if (!rc) return 0;
        if (rc < 0 || h[0] >= CORE_MESSAGE) return 1;
        unsigned n = decode_size(h + 1);
        if (!n || n > sizeof(args) || move_bytes(0, args, n) != 1) return 1;
        buf_reset(&Rp);
        int ok = invoke(h[0], args, n);
        if (Rp.overflow || !text((const uint8_t *)Rp.p, (unsigned)Rp.len)) {
            buf_reset(&Rp);
            buf_str(&Rp, "tools: non-text or oversized output");
            ok = 0;
        }
        h[0] = ok ? CORE_SUCCESS : CORE_ERROR;
        encode_size(h + 1, (unsigned)Rp.len);
        if (move_bytes(1, h, CORE_HEADER) != 1 ||
            move_bytes(1, (uint8_t *)Rp.p, (unsigned)Rp.len) != 1) return 1;
    }
}
