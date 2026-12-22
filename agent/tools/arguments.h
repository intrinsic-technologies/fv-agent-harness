#ifndef FV_TOOL_ARGUMENTS_H
#define FV_TOOL_ARGUMENTS_H

#include <stdint.h>
#include "../common/core_wire.h"
#include "abi.h"

/* All three outputs belong to a single synchronous command. Use only on success.
 * Path buffers hold MAX_PATH_LEN bytes and value holds CORE_ARGS_MAX + 1. */
int tool_args(unsigned tag, const uint8_t *raw, unsigned n,
              char *first, char *second, char *value);

#endif
