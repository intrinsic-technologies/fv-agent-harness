/* The private page only supplies the guest MAC. The sole token source is
 * the kernel's service-only read of /secret/api_token. */
#include "launch.h"
#include "../lib/sys.h"
#include "start_page.h"

_Static_assert(DIRECT_LIMIT == API_TOKEN_MAX, "service token buffer must match the kernel ABI");
_Static_assert(DIRECT_PAGE == sizeof(struct start_page), "network page size");
_Static_assert(START_PAGE_VERSION == 1, "review the page format on version change");

void erase(void *p, size_t length) {
    volatile uint8_t *q = p;
    while (length--) *q++ = 0;
}

int consume_page(struct launch *out, volatile uint8_t *page) {
    /* Version 1, little endian. All bytes outside the version and MAC are
     * reserved and must be zero, so a page that carries a credential fails. */
    const unsigned mac_offset = offsetof(struct start_page, mac);
    int ok = page[0] == START_PAGE_VERSION;
    for (unsigned i = 1; i < mac_offset; ++i) if (page[i]) ok = 0;
    uint8_t mac = 0;
    for (unsigned i = 0; i < sizeof(out->mac); ++i) {
        out->mac[i] = page[mac_offset + i];
        mac |= out->mac[i];
    }
    for (unsigned i = mac_offset + sizeof(out->mac); i < DIRECT_PAGE; ++i)
        if (page[i]) ok = 0;
    for (unsigned i = 0; i < DIRECT_PAGE; ++i) page[i] = 0;
    if (!ok || !mac || (out->mac[0] & 1)) goto invalid;

    erase(out->bytes, sizeof(out->bytes));
    long size = syscall1(SYS_READ_API_TOKEN, (long)out->bytes);
    if (size <= 0 || size > DIRECT_LIMIT) goto invalid;
    for (long i = 0; i < size; ++i) {
        uint8_t c = out->bytes[i];
        if (!((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') ||
              (c >= '0' && c <= '9') || c == '-' || c == '_' || c == '.')) ok = 0;
    }
    if (!ok) goto invalid;
    out->length = (unsigned)size;
    return 1;

invalid:
    erase(out, sizeof(*out));
    return 0;
}
