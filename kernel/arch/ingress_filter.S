/*
 * ingress_filter.S: inbound frame check.
 *
 *   uint64_t eth_ingress_check(const struct FilterCfg *cfg,   RDI
 *                              const uint8_t *frame,          RSI
 *                              uint64_t len);                 RDX
 *
 * Returns 1 iff Kernel.Spec.PacketFilter.allowedIngressFrame cfg frame[0, len)
 * (proofs/Kernel/Spec/Guarantees/Network.lean) and 0 otherwise, on the whole completed Ethernet frame,
 * before any truncation or user copy:
 *   - 54 <= len <= 1514 (Ethernet padding allowed: only 14 + totalLen <= len is required)
 *   - Eth[0..6) == nic_mac, Eth[6..12) == next_hop_mac, EtherType == 0x0800
 *   - IPv4: byte 14 == 0x45, 40 <= totalLen, 14 + totalLen <= len, (flags_frag & 0x3FFF) == 0,
 *           protocol == 6, source == provider_ip, destination == local_ip, header checksum
 *   - TCP:  5 <= dataOffset, 4 * dataOffset <= tcpLen (tcpLen = totalLen - 20 in Nat),
 *           source port == provider_port, checksum over the pseudo-header and
 *           frame[34, 34 + tcpLen) (an odd final byte is padded)
 *
 * Written in assembly so that the instruction stream is exactly what is reviewed: a bounded
 * scalar leaf with no call, no store, no stack access and no memory local. Every conditional
 * branch depends on `len` alone (the public, device-reported length):
 *   - the length guard;
 *   - the IPv4 header loop (fixed: 10 iterations);
 *   - the TCP loop over the byte pairs of [34, len) and the final odd byte (len odd).
 * Frame bytes never decide a branch, an address or a loop bound. Each comparison is folded
 * into the accumulator R8D ("bad", 0 iff accepted) with integer arithmetic, and the
 * header-derived end of the datagram selects checksum bytes through an all-ones/zero mask.
 * Loads: cfg[0, 22) and frame[0, 48) at fixed offsets, frame[34, len) at public offsets; no
 * byte at or beyond frame + len is read. All sums are 32-bit, as the Lean UInt32 sums (none
 * exceeds 2^27 here).
 *
 * Registers: RAX, RCX, RDI, R8, R9, R10, R11 are written (RDX, RSI only read). On return RAX is
 * the result, RDI = len - 1 or the untouched cfg pointer (both public), R11 = the final public
 * loop index, and RCX, R8, R9, R10 (the only registers that held frame-derived values) are zero.
 * The last instruction that writes RFLAGS is an XOR, so RFLAGS on return does not depend on
 * the frame either.
 */
#include "nmi_tx_const.h"

/* FilterCfg offsets. They must match the C structure in src/kernel.h. */
#define CFG_NEXT_HOP_MAC  0
#define CFG_NIC_MAC       6
#define CFG_LOCAL_IP      12
#define CFG_PROVIDER_IP   16
#define CFG_PROVIDER_PORT 20

/* EAX = big-endian 16-bit word at frame + off (uses ECX). */
.macro BE16 off
        movzbl  \off(%rsi), %eax
        shll    $8, %eax
        movzbl  \off+1(%rsi), %ecx
        orl     %ecx, %eax
.endm

/* EAX = big-endian 32-bit word at frame + off (uses ECX). */
.macro BE32 off
        BE16    \off
        shll    $8, %eax
        movzbl  \off+2(%rsi), %ecx
        orl     %ecx, %eax
        shll    $8, %eax
        movzbl  \off+3(%rsi), %ecx
        orl     %ecx, %eax
.endm

/* bad |= PacketFilter.csumFold(R10D) != 0: two folds, then the 16-bit complement (uses EAX). */
.macro FOLD_INTO_BAD
        movl    %r10d, %eax
        andl    $0xFFFF, %eax
        shrl    $16, %r10d
        addl    %eax, %r10d
        movl    %r10d, %eax
        andl    $0xFFFF, %eax
        shrl    $16, %r10d
        addl    %eax, %r10d
        notl    %r10d
        andl    $0xFFFF, %r10d
        orl     %r10d, %r8d
.endm

/* R10D += (frame[R11 + k] & mask) << sh, mask = all ones iff R11 + k <= R9D (= end - 1).
 * Uses EAX, ECX. */
.macro MASKED_BYTE k, sh
        leal    -\k(%r9), %eax
        subl    %r11d, %eax                     /* end - 1 - (i + k): negative iff i + k >= end */
        shrl    $31, %eax
        subl    $1, %eax                        /* all ones iff i + k < end, else 0 */
        movzbl  \k(%rsi,%r11), %ecx
        andl    %ecx, %eax
        shll    $\sh, %eax
        addl    %eax, %r10d
.endm

        .text
        .globl  eth_ingress_check
        .type   eth_ingress_check, @function
        .balign 16
eth_ingress_check:
        leaq    -54(%rdx), %rax
        cmpq    $(1514 - 54), %rax
        ja      9f                              /* len < 54 or len > 1514 (public) */
        xorl    %r8d, %r8d                      /* bad = 0 */

        /* Ethernet: frame[0, 6) == nic_mac, frame[6, 12) == next_hop_mac (byte arrays). */
        movl    0(%rsi), %eax
        movl    CFG_NIC_MAC(%rdi), %ecx
        xorl    %ecx, %eax
        orl     %eax, %r8d
        movzwl  4(%rsi), %eax
        movzwl  CFG_NIC_MAC+4(%rdi), %ecx
        xorl    %ecx, %eax
        orl     %eax, %r8d
        movl    6(%rsi), %eax
        movl    CFG_NEXT_HOP_MAC(%rdi), %ecx
        xorl    %ecx, %eax
        orl     %eax, %r8d
        movzwl  10(%rsi), %eax
        movzwl  CFG_NEXT_HOP_MAC+4(%rdi), %ecx
        xorl    %ecx, %eax
        orl     %eax, %r8d
        BE16    12                              /* EtherType == 0x0800 */
        xorl    $0x0800, %eax
        orl     %eax, %r8d

        /* IPv4 fixed fields. */
        movzbl  14(%rsi), %eax                  /* version 4, IHL 5 */
        xorl    $0x45, %eax
        orl     %eax, %r8d
        BE16    20                              /* MF = 0, fragment offset = 0 */
        andl    $0x3FFF, %eax
        orl     %eax, %r8d
        movzbl  23(%rsi), %eax                  /* protocol TCP */
        xorl    $6, %eax
        orl     %eax, %r8d
        BE32    26                              /* source = provider */
        movl    CFG_PROVIDER_IP(%rdi), %ecx
        xorl    %ecx, %eax
        orl     %eax, %r8d
        BE32    30                              /* destination = this machine */
        movl    CFG_LOCAL_IP(%rdi), %ecx
        xorl    %ecx, %eax
        orl     %eax, %r8d
        BE16    34                              /* TCP source port = provider port */
        movzwl  CFG_PROVIDER_PORT(%rdi), %ecx
        xorl    %ecx, %eax
        orl     %eax, %r8d

        /* Lengths. R9D = totalLen, R11D = tcpLen. */
        BE16    16
        movl    %eax, %r9d
        leal    -40(%r9), %eax                  /* 40 <= totalLen */
        shrl    $31, %eax
        orl     %eax, %r8d
        leal    14(%r9), %ecx                   /* 14 + totalLen <= len */
        movl    %edx, %eax
        subl    %ecx, %eax
        shrl    $31, %eax
        orl     %eax, %r8d
        leal    -20(%r9), %r11d                 /* tcpLen = totalLen - 20, or 0 if negative */
        movl    %r11d, %eax
        shrl    $31, %eax
        subl    $1, %eax
        andl    %eax, %r11d
        movzbl  46(%rsi), %eax                  /* dataOffset = frame[46] >> 4 */
        shrl    $4, %eax
        leal    -5(%rax), %ecx                  /* 5 <= dataOffset */
        shrl    $31, %ecx
        orl     %ecx, %r8d
        shll    $2, %eax                        /* 4 * dataOffset <= tcpLen */
        movl    %r11d, %ecx
        subl    %eax, %ecx
        shrl    $31, %ecx
        orl     %ecx, %r8d

        /* IPv4 header checksum: words of frame[14, 34) (fixed 10 iterations). */
        xorl    %r10d, %r10d
        movl    $14, %ecx
1:      movzbl  (%rsi,%rcx), %eax
        shll    $8, %eax
        addl    %eax, %r10d
        movzbl  1(%rsi,%rcx), %eax
        addl    %eax, %r10d
        addl    $2, %ecx
        cmpl    $34, %ecx
        jb      1b
        FOLD_INTO_BAD

        /* TCP checksum: pseudo-header (source, destination, protocol 6, tcpLen) ... */
        leal    6(%r11), %r10d
        BE16    26
        addl    %eax, %r10d
        BE16    28
        addl    %eax, %r10d
        BE16    30
        addl    %eax, %r10d
        BE16    32
        addl    %eax, %r10d
        /* ... then frame[34, 34 + tcpLen) through masks. Loop i = 34, 36, ... while
         * i + 1 < len (public), then the last byte if len is odd (public). R9D = end - 1. */
        leal    33(%r11), %r9d
        movl    $34, %r11d
        leal    -1(%rdx), %edi
2:      cmpl    %edi, %r11d
        jae     3f
        MASKED_BYTE 0, 8                        /* even offset: high byte of the word */
        MASKED_BYTE 1, 0
        addl    $2, %r11d
        jmp     2b
3:      cmpl    %edx, %r11d
        jae     4f
        MASKED_BYTE 0, 8                        /* odd len: final byte, padded with zero */
4:      FOLD_INTO_BAD

        xorl    %eax, %eax
        testl   %r8d, %r8d
        sete    %al                             /* RAX = (bad == 0) */
        xorl    %ecx, %ecx                      /* clear every frame-derived register */
        xorl    %r8d, %r8d
        xorl    %r9d, %r9d
        xorl    %r10d, %r10d                    /* last RFLAGS writer: constant flags */
        retq
9:      xorl    %eax, %eax
        retq
        .size   eth_ingress_check, . - eth_ingress_check
