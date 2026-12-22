#ifndef DIRECT_HTTP_H
#define DIRECT_HTTP_H
#include "launch.h"
#define DIRECT_BODY_MAX (4u * 1024 * 1024)

/* A single POST on a fresh authenticated connection. A zero return is terminal. */
unsigned post(const struct launch *access, const uint8_t *body, unsigned length, uint8_t *out);
#endif
