/*
 * trap.S: hardened ring-0 entry/exit stubs.
 *
 *  - syscall_entry (LSTAR): no SWAPGS; fixed absolute kernel stack; full trap frame;
 *    C syscall_dispatch; canonical RCX check + R11 sanitization; SYSRETQ.
 *  - isr_db_ist1 (vector 1, IST1): `#DB` delivered at LSTAR (ring-3 `popfq; syscall`
 *    with TF = 1) returns straight to LSTAR with TF = IF = 0; ring-3 `#DB` kills the caller.
 *  - isr_stub_N -> isr_fault_common (RSP0): cld, user fault -> fault_dispatch (terminate
 *    caller, reschedule). A CPL-0 fault (a kernel bug) parks in kernel_fault_halt.
 *  - isr_stub_2 (NMI): one IRETQ. The permanent IDT uses IST2 from its first LIDT.
 *  - enter_user_iretq / exit_user_sysretq: validated returns to ring 3.
 *  - ctx_save_fp / ctx_restore_fp: FXSAVE64 / FXRSTOR64 on 16-byte-aligned 512-byte buffers.
 *
 * Trap frame layout: kconst.h TF_* (== struct trapframe in src/kernel.h), always at
 * K_TF_ADDR = K_KSTACK_TOP - TF_SIZE on every entry from ring 3.
 */
#include "kconst.h"

.macro PUSH_GPRS
        pushq   %rax
        pushq   %rbx
        pushq   %rcx
        pushq   %rdx
        pushq   %rsi
        pushq   %rdi
        pushq   %rbp
        pushq   %r8
        pushq   %r9
        pushq   %r10
        pushq   %r11
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
.endm

.macro POP_GPRS
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %r11
        popq    %r10
        popq    %r9
        popq    %r8
        popq    %rbp
        popq    %rdi
        popq    %rsi
        popq    %rdx
        popq    %rcx
        popq    %rbx
        popq    %rax
.endm

        .text

/* ------------------------------------------------------------------------------------- */
/* SYSCALL entry (IA32_LSTAR). RCX = user RIP, R11 = user RFLAGS, RSP = user RSP.          */
/* SFMASK has already cleared TF, IF, DF, NT, AC.                                         */
/* ------------------------------------------------------------------------------------- */
        .globl  syscall_entry
        .type   syscall_entry, @function
        .balign 16
syscall_entry:
        movq    %rsp, syscall_user_rsp(%rip)
        movq    $K_KSTACK_TOP, %rsp
        pushq   $USER_SS
        pushq   syscall_user_rsp(%rip)
        pushq   %r11
        pushq   $USER_CS
        pushq   %rcx
        pushq   $0
        pushq   $SYSCALL_VECTOR
        PUSH_GPRS
        cld
        movq    %rsp, %rdi
        call    syscall_dispatch
        jmp     trap_exit
        .size   syscall_entry, . - syscall_entry

/* trap_exit: RSP = trap frame, RAX = resume mode (0 = SYSRETQ, otherwise IRETQ). */
        .globl  trap_exit
        .type   trap_exit, @function
trap_exit:
        movq    %rsp, %rdi
        testq   %rax, %rax
        jnz     enter_user_iretq
        jmp     exit_user_sysretq
        .size   trap_exit, . - trap_exit

/* exit_user_sysretq(struct trapframe *tf): validated SYSRETQ to ring 3. */
        .globl  exit_user_sysretq
        .type   exit_user_sysretq, @function
exit_user_sysretq:
        movq    %rdi, %rsp
        cmpq    $USER_CS, TF_CS(%rsp)
        jne     trap_bad_return
        cmpq    $USER_SS, TF_SS(%rsp)
        jne     trap_bad_return
        movq    TF_RIP(%rsp), %rcx
        movq    %rcx, %rax
        shrq    $47, %rax                       /* RCX < 0x0000_8000_0000_0000 */
        jnz     trap_bad_return
        movq    TF_RFLAGS(%rsp), %r11
        andq    $~RFLAGS_USER_CLEAR, %r11       /* IOPL = 0, IF = 0, NT = 0, TF = 0 */
        orq     $RFLAGS_FIXED1, %r11
        movq    TF_R15(%rsp), %r15
        movq    TF_R14(%rsp), %r14
        movq    TF_R13(%rsp), %r13
        movq    TF_R12(%rsp), %r12
        movq    TF_R10(%rsp), %r10
        movq    TF_R9(%rsp), %r9
        movq    TF_R8(%rsp), %r8
        movq    TF_RBP(%rsp), %rbp
        movq    TF_RDI(%rsp), %rdi
        movq    TF_RSI(%rsp), %rsi
        movq    TF_RDX(%rsp), %rdx
        movq    TF_RBX(%rsp), %rbx
        movq    TF_RAX(%rsp), %rax
        movq    TF_RSP(%rsp), %rsp
        sysretq
        .size   exit_user_sysretq, . - exit_user_sysretq

/* enter_user_iretq(struct trapframe *tf): validated IRETQ to ring 3 (all GPRs restored). */
        .globl  enter_user_iretq
        .type   enter_user_iretq, @function
enter_user_iretq:
        movq    %rdi, %rsp
        cmpq    $USER_CS, TF_CS(%rsp)
        jne     trap_bad_return
        cmpq    $USER_SS, TF_SS(%rsp)
        jne     trap_bad_return
        movq    TF_RIP(%rsp), %rax
        shrq    $47, %rax
        jnz     trap_bad_return
        movq    TF_RSP(%rsp), %rax
        shrq    $47, %rax
        jnz     trap_bad_return
        movq    TF_RFLAGS(%rsp), %rax
        andq    $~RFLAGS_USER_CLEAR, %rax
        orq     $RFLAGS_FIXED1, %rax
        movq    %rax, TF_RFLAGS(%rsp)
        POP_GPRS
        addq    $16, %rsp                       /* vector, error code */
        iretq
        .size   enter_user_iretq, . - enter_user_iretq

/* A resume frame failed validation: terminate the owner, pick another task, retry. */
        .type   trap_bad_return, @function
trap_bad_return:
        movq    %rsp, %rdi
        call    trap_bad_resume
        jmp     trap_exit
        .size   trap_bad_return, . - trap_bad_return

/* kernel_start_user(): leave the boot stack and enter the first task. */
        .globl  kernel_start_user
        .type   kernel_start_user, @function
kernel_start_user:
        movq    $K_TF_ADDR, %rsp
        movq    %rsp, %rdi
        call    sched_first
        jmp     trap_exit
        .size   kernel_start_user, . - kernel_start_user

/* ------------------------------------------------------------------------------------- */
/* Vector 1 (#DB) on IST1                                                                 */
/* ------------------------------------------------------------------------------------- */
        .globl  isr_db_ist1
        .type   isr_db_ist1, @function
        .balign 16
isr_db_ist1:
        cld
        testb   $3, 8(%rsp)                     /* saved CS RPL */
        jnz     1f
        /* CPL-0 #DB: only legal at LSTAR (pending TF trap from ring-3 `popfq; syscall`). */
        pushq   %rax
        movq    $syscall_entry, %rax
        cmpq    %rax, 8(%rsp)                   /* saved RIP == LSTAR */
        jne     kernel_fault_halt
        cmpq    $KERNEL_CS, 16(%rsp)            /* saved CS == kernel CS */
        jne     kernel_fault_halt
        andq    $~(RFLAGS_TF | RFLAGS_IF), 24(%rsp)
        popq    %rax
        iretq
1:      /* Ring-3 #DB: move the hardware frame onto RSP0 and terminate the caller. */
        pushq   %rax
        movq    8(%rsp), %rax
        movq    %rax, K_KSTACK_TOP - 40
        movq    16(%rsp), %rax
        movq    %rax, K_KSTACK_TOP - 32
        movq    24(%rsp), %rax
        movq    %rax, K_KSTACK_TOP - 24
        movq    32(%rsp), %rax
        movq    %rax, K_KSTACK_TOP - 16
        movq    40(%rsp), %rax
        movq    %rax, K_KSTACK_TOP - 8
        popq    %rax
        movq    $(K_KSTACK_TOP - 40), %rsp
        pushq   $0
        pushq   $1
        jmp     isr_fault_common
        .size   isr_db_ist1, . - isr_db_ist1

/* ------------------------------------------------------------------------------------- */
/* Exception vectors 0, 2..31 on RSP0                                                     */
/* ------------------------------------------------------------------------------------- */
.macro ISR_NOERR vec
        .type   isr_stub_\vec, @function
        .balign 16
isr_stub_\vec:
        pushq   $0
        pushq   $\vec
        jmp     isr_fault_common
        .size   isr_stub_\vec, . - isr_stub_\vec
.endm

.macro ISR_ERR vec
        .type   isr_stub_\vec, @function
        .balign 16
isr_stub_\vec:
        pushq   $\vec
        jmp     isr_fault_common
        .size   isr_stub_\vec, . - isr_stub_\vec
.endm

        ISR_NOERR 0

/* NMI delivery and IRETQ take exactly two steps. */
        .type   isr_stub_2, @function
        .balign 16
isr_stub_2:
        iretq
        .size   isr_stub_2, . - isr_stub_2

        ISR_NOERR 3
        ISR_NOERR 4
        ISR_NOERR 5
        ISR_NOERR 6
        ISR_NOERR 7
        ISR_ERR   8
        ISR_NOERR 9
        ISR_ERR   10
        ISR_ERR   11
        ISR_ERR   12
        ISR_ERR   13
        ISR_ERR   14
        ISR_NOERR 15
        ISR_NOERR 16
        ISR_ERR   17
        ISR_NOERR 18
        ISR_NOERR 19
        ISR_NOERR 20
        ISR_ERR   21
        ISR_NOERR 22
        ISR_NOERR 23
        ISR_NOERR 24
        ISR_NOERR 25
        ISR_NOERR 26
        ISR_NOERR 27
        ISR_NOERR 28
        ISR_ERR   29
        ISR_ERR   30
        ISR_NOERR 31

/* [rsp] = vector, [rsp+8] = error code, [rsp+16] = RIP, [rsp+24] = CS, ... */
        .globl  isr_fault_common
        .type   isr_fault_common, @function
        .balign 16
isr_fault_common:
        cld
        testb   $3, 24(%rsp)
        jz      kernel_fault_halt
        PUSH_GPRS
        movq    %rsp, %rdi
        call    fault_dispatch
        jmp     trap_exit
        .size   isr_fault_common, . - isr_fault_common

/* Reached only on a fault in ring 0, which is a kernel bug: park forever, IF = 0, no HLT. */
        .globl  kernel_fault_halt
        .type   kernel_fault_halt, @function
kernel_fault_halt:
1:      jmp     1b
        .size   kernel_fault_halt, . - kernel_fault_halt

/* ------------------------------------------------------------------------------------- */
/* FP context: 64-bit FXSAVE64 / FXRSTOR64 (REX.W) on 16-byte-aligned 512-byte buffers     */
/* ------------------------------------------------------------------------------------- */
        .globl  ctx_save_fp
        .type   ctx_save_fp, @function
        .balign 16
ctx_save_fp:
        fxsave64 (%rdi)
        ret
        .size   ctx_save_fp, . - ctx_save_fp

        .globl  ctx_restore_fp
        .type   ctx_restore_fp, @function
        .balign 16
ctx_restore_fp:
        fxrstor64 (%rdi)
        ret
        .size   ctx_restore_fp, . - ctx_restore_fp

/* ------------------------------------------------------------------------------------- */
        .section .rodata
        .balign 8
        .globl  isr_stub_table
isr_stub_table:
        .quad   isr_stub_0, isr_db_ist1, isr_stub_2, isr_stub_3
        .quad   isr_stub_4, isr_stub_5, isr_stub_6, isr_stub_7
        .quad   isr_stub_8, isr_stub_9, isr_stub_10, isr_stub_11
        .quad   isr_stub_12, isr_stub_13, isr_stub_14, isr_stub_15
        .quad   isr_stub_16, isr_stub_17, isr_stub_18, isr_stub_19
        .quad   isr_stub_20, isr_stub_21, isr_stub_22, isr_stub_23
        .quad   isr_stub_24, isr_stub_25, isr_stub_26, isr_stub_27
        .quad   isr_stub_28, isr_stub_29, isr_stub_30, isr_stub_31

        .bss
        .balign 8
        .globl  syscall_user_rsp
syscall_user_rsp:
        .quad   0
