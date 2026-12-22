#ifndef DIRECT_LAUNCH_H
#define DIRECT_LAUNCH_H
#include <stdint.h>
#include <stddef.h>
#define DIRECT_PAGE 4096
#define DIRECT_LIMIT 1024
struct launch {
    uint8_t mac[6];
    unsigned length;
    uint8_t bytes[DIRECT_LIMIT];
};
/* Scrub the network page, read /secret/api_token once on valid input,
 * and clear the entire launch record on any failure. */
int consume_page(struct launch *out, volatile uint8_t *page);
void erase(void *p, size_t length);
#endif
