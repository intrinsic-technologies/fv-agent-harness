/*
 * next_limits.c: data-only object holding the two transmit limits (core .rodata, last in the image).
 * Built with the optional -DFV_MAX_TX_FRAMES=... / -DFV_MAX_TX_BYTES=... (make variables of the
 * same names); the defaults are in arch/nmi_tx_const.h. Any executable byte is a build error.
 * The linked image stores this file's name in its symbol table, so renaming the file changes the
 * pinned image.
 */
#include <stdint.h>
#include "../arch/nmi_tx_const.h"

extern const uint64_t tx_limit_frames;
extern const uint64_t tx_limit_bytes;
const uint64_t tx_limit_frames = FV_MAX_TX_FRAMES;
const uint64_t tx_limit_bytes = FV_MAX_TX_BYTES;
