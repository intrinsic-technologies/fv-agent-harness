/*
 * tx_budget.c: transmit budget.
 *
 *   tx_used_frames, tx_used_bytes  u64 used-counters in core .bss (outside the NIC window and
 *                                  the NIC .bss): zero at boot, never reset, and written only by
 *                                  tx_budget_charge below.
 *   tx_limit_frames, tx_limit_bytes  u64 limits in core .rodata (src/next_limits.c, build-time
 *                                  FV_MAX_TX_FRAMES / FV_MAX_TX_BYTES in arch/nmi_tx_const.h).
 *
 * The NIC driver calls tx_budget_charge(len) on the transmit path after the frame passed
 * validation (length, user copy, egress filter) and before it writes the descriptor that lets
 * the device emit the frame, so both charges are reserved before the doorbell. A completion
 * never charges. On exhaustion the backend releases its slot and returns -TX_BUDGET_ERRNO.
 * Invariant: tx_used_frames <= tx_limit_frames and tx_used_bytes <= tx_limit_bytes.
 */
#include "kernel.h"
#include "../arch/nmi_tx_const.h"

_Static_assert(TX_BUDGET_ERRNO == ENOSPC, "budget exhaustion is -ENOSPC");
_Static_assert(K_NMI_STACK_BOTTOM >= K_TSS_PA + K_TSS_LIMIT + 1, "NMI page above the TSS/IOPB");
_Static_assert(K_NMI_STACK_TOP <= K_IST1_BOTTOM, "NMI page below IST1");
_Static_assert(K_NMI_STACK_TOP % 16 == 0, "IST2 top is 16-byte aligned (frame at top - 40)");
_Static_assert(K_TSS_IST2_PA == 0x0120202C && K_IDT_NMI_IST_PA == 0x01201024, "IST2 addresses");
_Static_assert(K_NMI_STACK_TOP == 0x01209000, "IST2 stack top");

uint64_t tx_used_frames;
uint64_t tx_used_bytes;

/*
 * Bounded scalar leaf (no call, no loop): charge one frame of `len` bytes iff both budgets have
 * room. Returns 1 after charging, 0 with both counters unchanged. Each subtraction subtracts a
 * smaller value from a larger one (the first two tests establish it), so none can wrap.
 */
uint64_t tx_budget_charge(uint64_t len) {
    uint64_t frames = tx_used_frames;
    uint64_t bytes = tx_used_bytes;
    uint64_t max_frames = tx_limit_frames;
    uint64_t max_bytes = tx_limit_bytes;
    if (frames >= max_frames || bytes > max_bytes || max_bytes - bytes < len) return 0;
    tx_used_frames = frames + 1;
    tx_used_bytes = bytes + len;
    return 1;
}
