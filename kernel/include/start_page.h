#ifndef FV_START_PAGE_H
#define FV_START_PAGE_H

#include <stddef.h>
#include <stdint.h>

/* Public startup ABI. Reserved bytes and padding are always zero. */
#define START_PAGE_VA UINT64_C(0x103ef0000)
#define START_PAGE_VERSION 1u

struct start_page {
    uint32_t version;
    uint8_t reserved[1052];
    uint8_t mac[6];
    uint8_t padding[3034];
};

_Static_assert(offsetof(struct start_page, mac) == 0x420, "MAC offset");
_Static_assert(sizeof(struct start_page) == 4096, "startup page size");
#endif
