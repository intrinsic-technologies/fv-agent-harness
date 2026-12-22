/*
 * arch.S: leaf helpers for the few privileged / special instructions the C kernel needs.
 * Port I/O is used during PCI setup. Runtime ENA access is via MMIO.
 */
#include "kconst.h"

        .text

        .globl  arch_outb
        .type   arch_outb, @function
arch_outb:                      /* (uint16_t port, uint8_t val) */
        movl    %esi, %eax
        movl    %edi, %edx
        outb    %al, %dx
        ret
        .size   arch_outb, . - arch_outb

        .globl  arch_outw
        .type   arch_outw, @function
arch_outw:                      /* (uint16_t port, uint16_t val) */
        movl    %esi, %eax
        movl    %edi, %edx
        outw    %ax, %dx
        ret
        .size   arch_outw, . - arch_outw

        .globl  arch_outl
        .type   arch_outl, @function
arch_outl:                      /* (uint16_t port, uint32_t val) */
        movl    %esi, %eax
        movl    %edi, %edx
        outl    %eax, %dx
        ret
        .size   arch_outl, . - arch_outl

        .globl  arch_inb
        .type   arch_inb, @function
arch_inb:                       /* uint8_t (uint16_t port) */
        movl    %edi, %edx
        xorl    %eax, %eax
        inb     %dx, %al
        ret
        .size   arch_inb, . - arch_inb

        .globl  arch_inw
        .type   arch_inw, @function
arch_inw:
        movl    %edi, %edx
        xorl    %eax, %eax
        inw     %dx, %ax
        ret
        .size   arch_inw, . - arch_inw

        .globl  arch_inl
        .type   arch_inl, @function
arch_inl:
        movl    %edi, %edx
        inl     %dx, %eax
        ret
        .size   arch_inl, . - arch_inl

        .globl  arch_write_cr3
        .type   arch_write_cr3, @function
arch_write_cr3:                 /* (uint64_t pml4_pa): also flushes all (non-global) TLB entries */
        movq    %rdi, %cr3
        ret
        .size   arch_write_cr3, . - arch_write_cr3

        .globl  arch_rdtsc
        .type   arch_rdtsc, @function
arch_rdtsc:
        rdtsc
        shlq    $32, %rdx
        orq     %rdx, %rax
        ret
        .size   arch_rdtsc, . - arch_rdtsc

/* arch_set_user_segs(uint64_t fs_base): null DS/ES/FS/GS, FS_BASE = fs_base, GS_BASE = 0. */
        .globl  arch_set_user_segs
        .type   arch_set_user_segs, @function
arch_set_user_segs:
        xorl    %eax, %eax
        movw    %ax, %ds
        movw    %ax, %es
        movw    %ax, %fs
        movw    %ax, %gs
        movl    $MSR_FS_BASE, %ecx
        movl    %edi, %eax
        movq    %rdi, %rdx
        shrq    $32, %rdx
        wrmsr
        movl    $MSR_GS_BASE, %ecx
        xorl    %eax, %eax
        xorl    %edx, %edx
        wrmsr
        ret
        .size   arch_set_user_segs, . - arch_set_user_segs

/* arch_set_fs_base(uint64_t fs_base): FS_BASE only (arch_prctl on the running task). */
        .globl  arch_set_fs_base
        .type   arch_set_fs_base, @function
arch_set_fs_base:
        movl    $MSR_FS_BASE, %ecx
        movl    %edi, %eax
        movq    %rdi, %rdx
        shrq    $32, %rdx
        wrmsr
        ret
        .size   arch_set_fs_base, . - arch_set_fs_base

        .section .text.metal, "ax"
        .globl  arch_pa_bits
        .type   arch_pa_bits, @function
arch_pa_bits:
        pushq   %rbx
        movl    $0x80000000, %eax
        cpuid
        cmpl    $0x80000008, %eax
        jb      1f
        movl    $0x80000008, %eax
        cpuid
        movzbl  %al, %eax
        popq    %rbx
        ret
1:      xorl    %eax, %eax
        popq    %rbx
        ret
        .size   arch_pa_bits, . - arch_pa_bits

        .globl  arch_hypervisor
        .type   arch_hypervisor, @function
arch_hypervisor:
        pushq   %rbx
        movl    $1, %eax
        cpuid
        movl    %ecx, %eax
        shrl    $31, %eax
        popq    %rbx
        ret
        .size   arch_hypervisor, . - arch_hypervisor
