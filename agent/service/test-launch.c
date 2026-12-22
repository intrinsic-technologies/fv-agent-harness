/* Host test. Compile with cc -std=c11 -Ikernel/include agent/service/test-launch.c */
#include "../lib/sys.h"
#include "launch.h"
#include <assert.h>
#include <limits.h>
#include <string.h>

enum { MAC_OFFSET = 1056 };
static const uint8_t mac[] = {2, 0, 1, 2, 3, 4};
static uint8_t page[DIRECT_PAGE], token[DIRECT_LIMIT];
static struct launch out;
static long result;
static unsigned calls;

static void cleared(const void *data, size_t size) {
    const uint8_t *p = data;
    for (size_t i = 0; i < size; ++i) assert(!p[i]);
}

static long read_token(long nr, long dst) {
    assert(nr == SYS_READ_API_TOKEN && dst == (long)out.bytes);
    assert(!calls);
    ++calls;
    cleared(page, sizeof(page));
    if (result > 0 && result <= DIRECT_LIMIT) memcpy(out.bytes, token, (size_t)result);
    else out.bytes[0] = 'x';  /* Also erase a partial copy on error. */
    return result;
}

#define syscall1 read_token
#include "launch.c"
#undef syscall1

static void setup(void) {
    memset(&out, 0xa5, sizeof(out));
    memset(page, 0, sizeof(page));
    page[0] = 1;
    memcpy(page + MAC_OFFSET, mac, sizeof(mac));
    memset(token, 'a', sizeof(token));
    calls = 0;
    result = 1;
}

static void check(int enabled, unsigned expected_calls) {
    assert(consume_page(&out, page) == enabled);
    assert(calls == expected_calls);
    cleared(page, sizeof(page));
    if (!enabled) {
        cleared(&out, sizeof(out));
        return;
    }
    assert(!memcmp(out.mac, mac, sizeof(mac)));
    assert(out.length == result && !memcmp(out.bytes, token, out.length));
    cleared(out.bytes + out.length, sizeof(out.bytes) - out.length);
}

int main(void) {
    static const char allowed[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_.";
    for (int c = 0; c <= UCHAR_MAX; ++c) {
        setup();
        token[0] = (uint8_t)c;
        check(memchr(allowed, c, sizeof(allowed) - 1) != NULL, 1);
    }
    setup();
    result = DIRECT_LIMIT;
    check(1, 1);
    setup();
    result = DIRECT_LIMIT;
    token[DIRECT_LIMIT - 1] = '\n';
    check(0, 1);
    const long errors[] = {-ENOENT, -EIO, 0, DIRECT_LIMIT + 1, LONG_MAX};
    for (unsigned i = 0; i < sizeof(errors) / sizeof(errors[0]); ++i) {
        setup();
        result = errors[i];
        check(0, 1);
    }

    /* A page that carries a credential in its reserved bytes must disable
     * the service even if the protected file itself would be readable. */
    setup();
    page[4] = page[8] = page[16] = 1;
    page[32] = 'a';
    check(0, 0);
    setup();
    memset(page + MAC_OFFSET, 0, sizeof(mac));
    check(0, 0);
    setup();
    page[MAC_OFFSET] |= 1;
    check(0, 0);
    for (unsigned i = 0; i < DIRECT_PAGE; ++i) {
        if (i >= MAC_OFFSET && i < MAC_OFFSET + sizeof(mac)) continue;
        setup();
        page[i] ^= 1;
        check(0, 0);
    }
    return 0;
}
