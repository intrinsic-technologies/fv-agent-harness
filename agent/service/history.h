#ifndef DIRECT_HISTORY_H
#define DIRECT_HISTORY_H
#include <stdint.h>
#include "../common/core_wire.h"
struct body { const uint8_t *bytes; unsigned length; };

/* Each process starts once. A rejection permanently closes this conversation. */
struct body admit(const uint8_t *input, unsigned length);
struct body deliver(const uint8_t *response, unsigned length);
int finished(void);
#endif
