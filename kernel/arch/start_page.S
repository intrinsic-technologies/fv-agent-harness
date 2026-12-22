/* Clear the service startup page. Only the ABI version and the public
 * hardware MAC can be nonzero. The caller supplies a checked direct-map
 * pointer in RDI and DF = 0. No calls, spills or stack scratch. */
#include "nmi_tx_const.h"

#define MBI 0x800000

        .section .text.start_page, "ax"
        .globl initialize_start_page
        .type initialize_start_page, @function
initialize_start_page:
        xorl    %eax, %eax
        movl    $512, %ecx
        rep stosq
        subq    $4096, %rdi

        movb    $1, (%rdi)
        movl    metal_nic+24(%rip), %eax
        negl    %eax
        sbbl    %eax, %eax               /* -1 iff online */
        leaq    metal_nic+6(%rip), %rsi
        xorl    %ecx, %ecx
.Lmac:
        movb    (%rsi,%rcx), %dl
        andb    %al, %dl
        movb    %dl, 0x420(%rdi,%rcx)
        incl    %ecx
        cmpl    $6, %ecx
        jne     .Lmac

        movl    $MBI, %edi
        movl    $2048, %ecx
        xorl    %eax, %eax
        rep stosq
        xorl    %edi, %edi
        xorl    %esi, %esi
        xorl    %edx, %edx
        xorl    %ecx, %ecx
        xorl    %r8d, %r8d
        xorl    %r9d, %r9d
        xorl    %r10d, %r10d
        xorl    %r11d, %r11d
        xorl    %eax, %eax

        /* Any NMI from this point saves only public state. */
        .globl private_ist2_scrub_start, private_ist2_scrub_end
private_ist2_scrub_start:
        movq    $0, K_NMI_STACK_TOP-40
        movq    $0, K_NMI_STACK_TOP-32
        movq    $0, K_NMI_STACK_TOP-24
        movq    $0, K_NMI_STACK_TOP-16
        movq    $0, K_NMI_STACK_TOP-8
private_ist2_scrub_end:
        ret
        .size initialize_start_page, . - initialize_start_page
        .section .note.GNU-stack,"",@progbits
