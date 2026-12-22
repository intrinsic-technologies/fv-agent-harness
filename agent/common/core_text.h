#ifndef FV_CORE_TEXT_H
#define FV_CORE_TEXT_H
#include <stdint.h>

/* Reject NUL, overlong forms, isolated continuations, surrogates and > U+10FFFF. */
static int text(const uint8_t *p, unsigned n) {
    while (n) {
        unsigned c = *p++;
        --n;
        if (!c) return 0;
        if (c < 0x80) continue;
        if (c < 0xc2 || c > 0xf4) return 0;
        unsigned more = c < 0xe0 ? 1 : c < 0xf0 ? 2 : 3;
        if (more > n) return 0;
        if ((c == 0xe0 && *p < 0xa0) || (c == 0xed && *p >= 0xa0) ||
            (c == 0xf0 && *p < 0x90) || (c == 0xf4 && *p >= 0x90)) return 0;
        n -= more;
        for (unsigned j = 0; j < more; ++j) if ((*p++ & 0xc0) != 0x80) return 0;
    }
    return 1;
}

#endif
