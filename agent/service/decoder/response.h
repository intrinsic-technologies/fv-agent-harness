#ifndef FV_DIRECT_RESPONSE_H
#define FV_DIRECT_RESPONSE_H

#include <stdint.h>

/* One complete provider response, at most 4 * CORE_REPLY_MAX bytes.
 * model is the fixed NUL-terminated name. out is a separate CORE_REPLY_MAX
 * byte buffer. Returns the body length (no frame header), or zero with out
 * unchanged. Single caller only, the decoder reuses static scratch. */
unsigned direct_response(const uint8_t *raw, unsigned length, const char *model, uint8_t *out);

/* For the same bytes as the last successful direct_response, before the
 * next direct_response attempt. Copy exactly the original output objects
 * joined by commas into a separate cap-byte buffer. No outer brackets,
 * terminator or envelope. Returns zero without writing on failure. */
unsigned direct_history(const uint8_t *raw, unsigned length, uint8_t *out, unsigned cap);

#endif
