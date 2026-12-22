#ifndef FV_NMI_TX_CONST_H
#define FV_NMI_TX_CONST_H

#include "kconst.h"

/* ---- NMI (vector 2) on its own interrupt stack (TSS.IST2) ----
 * The NMI page lies between the descriptor tables and K_IST1_BOTTOM.
 * The CPU writes the frame on delivery. Startup page initialization clears the
 * five frame words before entry to the first user task. */
#define K_NMI_VECTOR        2
#define K_NMI_IST           2
#define K_NMI_STACK_BOTTOM  (K_BOOT_BASE + 0x8000)                   /* 0x01208000 */
#define K_NMI_STACK_SIZE    0x1000
#define K_NMI_STACK_TOP     (K_NMI_STACK_BOTTOM + K_NMI_STACK_SIZE)  /* 0x01209000 */
#define K_NMI_FRAME_BYTES   40                                       /* SS, RSP, RFLAGS, CS, RIP */
#define K_TSS_IST2_OFF      0x2C                                     /* 64-bit TSS: IST2 */
#define K_TSS_IST2_PA       (K_TSS_PA + K_TSS_IST2_OFF)              /* 0x0120202C */
#define K_IDT_GATE_IST_OFF  4                                        /* gate byte 4, bits 0..2 */
#define K_IDT_NMI_IST_PA    (K_IDT_PA + 16 * K_NMI_VECTOR + K_IDT_GATE_IST_OFF) /* 0x01201024 */

#define FV_MAX_NMI_STEPS    2       /* delivery + iretq */

/* ---- Transmit budget. Test defaults (no deployed quota was specified); override at
 * build time. Both limits are u64 words in .rodata (src/next_limits.c), never immediates, so
 * the .text bytes do not depend on the chosen pair. ---- */
#ifndef FV_MAX_TX_FRAMES
#define FV_MAX_TX_FRAMES    1048576
#endif
#ifndef FV_MAX_TX_BYTES
#define FV_MAX_TX_BYTES     1073741824
#endif
#define TX_BUDGET_ERRNO     28                                       /* ENOSPC, non-blocking */

#endif /* FV_NMI_TX_CONST_H */
