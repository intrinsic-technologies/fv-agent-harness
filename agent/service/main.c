/* One slot, one job, a private network page and one bounded token read.
 * No logging, general HTTP proxy, or retry of an uncertain POST. */
#include "../common/pipe.h"
#include "../lib/ulib.h"
#include "launch.h"
#include "start_page.h"
#include "http.h"
#include "history.h"

static uint8_t query[CORE_REQUEST_MAX], raw[DIRECT_BODY_MAX];
static struct launch access;

static int unavailable(void) {
    uint8_t failure[CORE_HEADER] = { CORE_NET_FAILURE, 0, 0, 0, 0 };
    erase(&access, sizeof(access));
    (void)move_bytes(CORE_NET_WRITE_FD, failure, sizeof(failure));
    return 1;
}

static int run(int enabled) {
    uint64_t began = now_ns();
    unsigned remaining = CORE_REQUEST_BUDGET;
    /* Each POST costs at least one byte. The remaining budget reaches
     * zero before the unsigned counter can wrap. */
    for (unsigned turn = 0; turn != ~0u; ++turn) {
        uint8_t h[CORE_HEADER];
        int received = move_bytes(CORE_NET_READ_FD, h, sizeof(h));
        if (!received) return 0;
        if (received < 0) return 1;
        unsigned length = decode_size(h + 1);
        if (h[0] != CORE_REQUEST || !length || length > sizeof(query)) return unavailable();
        if (move_bytes(CORE_NET_READ_FD, query, length) != 1) return 1;
        uint64_t now = now_ns();
        if (!enabled || !began || now < began)
            return unavailable();
        /* Preserve the instruction offsets used by the machine proofs.
         * The jump skips padding, with no branch on elapsed session time. */
        __asm__ volatile ("jmp 1f\n.fill 11,1,0x90\n1:" : : "a"(now - began));
        struct body request = admit(query, length);
        if (!request.length || request.length > remaining) return unavailable();
        remaining -= request.length;
        unsigned size = post(&access, request.bytes, request.length, raw);
        if (!size) return unavailable();
        struct body reply = deliver(raw, size);
        if (!reply.length) return unavailable();
        h[0] = CORE_REPLY;
        encode_size(h + 1, reply.length);
        if (move_bytes(CORE_NET_WRITE_FD, h, sizeof(h)) != 1 ||
            move_bytes(CORE_NET_WRITE_FD, (uint8_t *)reply.bytes, reply.length) != 1) return 1;
        if (finished()) return 0;
    }
    return 1;
}

int main(void) {
    int rc = run(consume_page(&access, (volatile uint8_t *)START_PAGE_VA));
    erase(&access, sizeof(access));
    return rc;
}
