/* GRUB Multiboot1, 32-bit protected mode to long mode. The header loads
 * the image linearly at 2 MiB. Build the direct maps before entering C,
 * then validate and relocate modules and set up PCI in metal_prepare. */
#include "../arch/nmi_tx_const.h"

/* ------------------------------------------------------------------------------------- */
/* Multiboot1 header (first bytes of the loaded image)                                    */
/* ------------------------------------------------------------------------------------- */
        .section .multiboot, "a"
        .balign 4
        .globl  mb_header
mb_header:
        .long   MB_HEADER_MAGIC
        .long   MB_HEADER_FLAGS
        .long   -(MB_HEADER_MAGIC + MB_HEADER_FLAGS)
        .long   mb_header               /* header_addr   */
        .long   __image_start           /* load_addr     */
        .long   __load_end              /* load_end_addr */
        .long   __bss_end               /* bss_end_addr  */
        .long   _start32                /* entry_addr    */

/* ------------------------------------------------------------------------------------- */
/* 32-bit protected-mode entry                                                            */
/* ------------------------------------------------------------------------------------- */
        .section .boot32, "ax"
        .code32
        .globl  _start32
        .type   _start32, @function
_start32:
        cli
        cld
        movl    $K_KSTACK_TOP, %esp
        movl    %eax, boot_mb_magic
        movl    %ebx, boot_mb_info

        /* GDT */
        movl    $gdt_template, %esi
        movl    $K_GDT_PA, %edi
        movl    $(GDT_BYTES / 4), %ecx
        rep movsl

        /* EBP = page-table pool base (boot_cfg.c asserts: page aligned, below the low map end
         * <= 4 GiB, so the high dword is zero and base | flags == base + flags). */
        movl    boot_layout + BLC_PT_PHYS_BASE, %ebp

        /* Clear the first nine pages, including the NIC and UART PTs. */
        movl    %ebp, %edi
        xorl    %eax, %eax
        movl    $(K_PT_ZERO_BYTES / 4), %ecx
        rep stosl

        movl    $0x1000, %ebx                   /* fill64 stride */

        /* PML4[0] -> PDPT_LOW */
        leal    (K_KPDPT_LOW_OFF | PTE_KNONLEAF)(%ebp), %eax
        movl    %eax, K_KPML4_OFF(%ebp)

        /* PDPT_LOW[j] -> PD_LOW + j*4K, j < low_map_gib (boot_cfg.c: 1 <= low_map_gib <= 4) */
        leal    K_KPDPT_LOW_OFF(%ebp), %edi
        leal    (K_KPD_LOW_OFF | PTE_KNONLEAF)(%ebp), %eax
        xorl    %edx, %edx
        movl    boot_layout + BLC_LOW_MAP_GIB, %ecx
        call    fill64

        /* PD_LOW entries -> PT_LOW pages (low_map_gib * 512) */
        leal    K_KPD_LOW_OFF(%ebp), %edi
        leal    (K_KPT_LOW_OFF | PTE_KNONLEAF)(%ebp), %eax
        xorl    %edx, %edx
        movl    boot_layout + BLC_LOW_MAP_GIB, %ecx
        shll    $9, %ecx
        call    fill64

        /* PT_LOW: identity 4 KiB leaves, A = D = 1, U/S = 0 (low_map_gib * 512 * 512) */
        leal    K_KPT_LOW_OFF(%ebp), %edi
        movl    $PTE_KLEAF, %eax
        xorl    %edx, %edx
        movl    boot_layout + BLC_LOW_MAP_GIB, %ecx
        shll    $18, %ecx
        call    fill64

        /* Leave the null page unmapped. */
        movl    $0, K_KPT_LOW_OFF(%ebp)
        movl    $0, K_KPT_LOW_OFF + 4(%ebp)

        /* Fixed high direct map [4 GiB, 256 GiB). */
        movl    boot_layout + BLC_HIGH_RAM_GIB, %ecx

        /* PML4[256] -> PDPT_HIGH */
        leal    (K_KPDPT_HIGH_OFF | PTE_KNONLEAF)(%ebp), %eax
        movl    %eax, K_KPML4_OFF + 8 * K_HIGH_PML4_IDX(%ebp)

        /* ESI = first GiB = high_ram_base >> 30 */
        movl    boot_layout + BLC_HIGH_RAM_BASE + 4, %esi
        shll    $2, %esi
        movl    boot_layout + BLC_HIGH_RAM_BASE, %eax
        shrl    $30, %eax
        orl     %eax, %esi

        /* PDPT_HIGH[first + j] -> PD_HIGH + (first + j)*4K, j < high_ram_gib (ECX) */
        leal    K_KPDPT_HIGH_OFF(%ebp, %esi, 8), %edi
        movl    %esi, %eax
        shll    $12, %eax
        leal    (K_KPD_HIGH_OFF | PTE_KNONLEAF)(%ebp, %eax), %eax
        xorl    %edx, %edx
        call    fill64

        /* PD_HIGH entries -> PT_HIGH pages (high_ram_gib * 512) */
        movl    %esi, %edi
        shll    $12, %edi
        leal    K_KPD_HIGH_OFF(%ebp, %edi), %edi
        leal    (K_KPT_HIGH_OFF | PTE_KNONLEAF)(%ebp), %eax
        xorl    %edx, %edx
        movl    boot_layout + BLC_HIGH_RAM_GIB, %ecx
        shll    $9, %ecx
        call    fill64

        /* PT_HIGH: 4 KiB leaves for PA = high_ram_base + i*4K (high_ram_gib * 512 * 512) */
        leal    K_KPT_HIGH_OFF(%ebp), %edi
        movl    boot_layout + BLC_HIGH_RAM_BASE, %eax
        orl     $PTE_KLEAF, %eax
        movl    boot_layout + BLC_HIGH_RAM_BASE + 4, %edx
        movl    boot_layout + BLC_HIGH_RAM_GIB, %ecx
        shll    $18, %ecx
        call    fill64
        /* Long mode: CR4, CR3, EFER, CR0 */
        movl    $(CR4_PAE | CR4_OSFXSR | CR4_OSXMMEXCPT), %eax
        movl    %eax, %cr4
        leal    K_KPML4_OFF(%ebp), %eax
        movl    %eax, %cr3
        movl    $MSR_EFER, %ecx
        rdmsr
        orl     $(EFER_LME | EFER_SCE | EFER_NXE), %eax
        wrmsr
        movl    %cr0, %eax
        andl    $~(CR0_EM | CR0_TS | CR0_AM), %eax
        orl     $(CR0_PE | CR0_MP | CR0_NE | CR0_WP | CR0_PG), %eax
        movl    %eax, %cr0
        /* Install the temporary NMI gate before the far jump. */
        call    boot_load_tables
        ljmp    $KERNEL_CS, $long_entry

/* fill64: write ECX 64-bit entries at EDI: value EDX:EAX, incremented by EBX each entry. */
fill64:
1:      movl    %eax, (%edi)
        movl    %edx, 4(%edi)
        addl    %ebx, %eax
        adcl    $0, %edx
        addl    $8, %edi
        subl    $1, %ecx
        jnz     1b
        ret
        .size   _start32, . - _start32

/* ------------------------------------------------------------------------------------- */
/* 64-bit long-mode continuation                                                          */
/* ------------------------------------------------------------------------------------- */
        .section .boot.text, "ax"
        .code64
        .globl  long_entry
        .type   long_entry, @function
long_entry:
        movw    $KERNEL_SS, %ax
        movw    %ax, %ss
        xorl    %eax, %eax
        movw    %ax, %ds
        movw    %ax, %es
        movw    %ax, %fs
        movw    %ax, %gs
        movq    $K_KSTACK_TOP, %rsp
        lgdt    gdtr64(%rip)

        /* TSS: zero, RSP0, IST1, IST2, IOPB offset */
        movq    $K_TSS_PA, %rdi
        xorl    %eax, %eax
        movl    $(104 / 8), %ecx
        rep stosq
        movq    $K_KSTACK_TOP, %rax
        movq    %rax, K_TSS_PA + 0x04
        movq    $K_IST1_TOP, %rax
        movq    %rax, K_TSS_PA + 0x24
        movq    $K_NMI_STACK_TOP, K_TSS_IST2_PA
        movw    $K_TSS_IOPB_OFF, K_TSS_PA + 0x66

        /* IOPB: 8192 bytes of 0xFF + trailing 0xFF sentinel (every port denied at CPL 3) */
        movq    $(K_TSS_PA + K_TSS_IOPB_OFF), %rdi
        movb    $0xFF, %al
        movl    $K_IOPB_BYTES, %ecx
        rep stosb
        movw    $TSS_SEL, %ax
        ltr     %ax
        /* Invalidate reset-state LDT so ring-3 TI=1 selectors raise #GP instead of
         * reading low linear addresses [0x0000, 0xFFFF] as supervisor LDT descriptors. */
        xorw    %ax, %ax
        lldt    %ax

        /* IDT: zero the page, then 32 DPL-0 interrupt gates; vector 1 (#DB) on IST1 */
        movq    $K_IDT_PA, %rdi
        xorl    %eax, %eax
        movl    $(4096 / 8), %ecx
        rep stosq
        xorl    %ecx, %ecx
2:      movq    isr_stub_table(, %rcx, 8), %rax
        movl    %eax, %edx
        andl    $0xFFFF, %edx
        orl     $(KERNEL_CS << 16), %edx
        movq    %rax, %rsi
        shrq    $16, %rsi
        andl    $0xFFFF, %esi
        shlq    $48, %rsi
        orq     %rsi, %rdx
        movabsq $0x00008E0000000000, %rsi       /* P = 1, DPL = 0, type = 64-bit interrupt gate */
        orq     %rsi, %rdx
        cmpl    $1, %ecx
        jne     3f
        movabsq $0x0000000100000000, %rsi       /* IST = 1 */
        orq     %rsi, %rdx
3:      movq    %rcx, %rsi
        shlq    $4, %rsi
        movq    %rdx, K_IDT_PA(%rsi)
        shrq    $32, %rax
        movq    %rax, K_IDT_PA + 8(%rsi)
        addl    $1, %ecx
        cmpl    $K_IDT_ENTRIES, %ecx
        jne     2b
        movb    $K_NMI_IST, K_IDT_NMI_IST_PA
        lidt    idtr64(%rip)

        /* Hardware breakpoints disabled */
        xorl    %eax, %eax
        movq    %rax, %dr7

        /* SYSCALL MSRs */
        movl    $MSR_STAR, %ecx
        xorl    %eax, %eax
        movl    $STAR_VALUE_HI, %edx
        wrmsr
        movl    $MSR_LSTAR, %ecx
        movq    $syscall_entry, %rax
        movq    %rax, %rdx
        shrq    $32, %rdx
        wrmsr
        movl    $MSR_FMASK, %ecx
        movl    $FMASK_VALUE, %eax
        xorl    %edx, %edx
        wrmsr
        movl    $MSR_FS_BASE, %ecx
        xorl    %eax, %eax
        xorl    %edx, %edx
        wrmsr
        movl    $MSR_GS_BASE, %ecx
        wrmsr

        /* Canonical masked x87/SSE image */
        movq    $fx_canonical, %rdi
        call    ctx_restore_fp

        movl    boot_mb_magic(%rip), %edi
        movl    boot_mb_info(%rip), %esi
        call    metal_prepare
        cmpq    $-1, %rax
        je      kernel_fault_halt
        movl    $0x800000, boot_mb_info(%rip)   /* canonical MBI after relocation */

        /* No live return address on this stack. Clear all preparation
         * scratch, including the temporary IDT and binary parameters. */
        movq    %rax, %rdx
        xorl    %eax, %eax
        movl    $K_KSTACK_BOTTOM, %edi
        movl    $((K_KSTACK_TOP - K_KSTACK_BOTTOM) / 8), %ecx
        rep stosq
        movq    %rdx, %rdi
        xorl    %edx, %edx
        xorl    %esi, %esi
        xorl    %ebx, %ebx
        xorl    %ebp, %ebp
        xorl    %r8d, %r8d
        xorl    %r9d, %r9d
        xorl    %r10d, %r10d
        xorl    %r11d, %r11d
        xorl    %r12d, %r12d
        xorl    %r13d, %r13d
        xorl    %r14d, %r14d
        xorl    %r15d, %r15d
        pushq   $2
        popfq
        call    kernel_main
        .globl  boot_halt
boot_halt:
        jmp     boot_halt
        .size   long_entry, . - long_entry

/* ------------------------------------------------------------------------------------- */
/* Boot data                                                                              */
/* ------------------------------------------------------------------------------------- */
        .section .rodata
        .balign 8
gdt_template:
        .quad   0x0000010000000000              /* 0x00 null (A preset; never loaded)   */
        .quad   0x00AF9B000000FFFF              /* 0x08 kernel code64, DPL0, A = 1      */
        .quad   0x00CF93000000FFFF              /* 0x10 kernel data,   DPL0, A = 1      */
        /* 0x18: STAR[63:48] SYSRET base placeholder. Deliberately NOT a DPL-3 32-bit code
         * segment: with no compatibility-mode code segment, ring 3 can never reach the
         * (unset) IA32_CSTAR vector. Non-present DPL-0 data descriptor, A = 1. */
        .quad   0x00CF13000000FFFF
        .quad   0x00CFF3000000FFFF              /* 0x20 user data,     DPL3, A = 1      */
        .quad   0x00AFFB000000FFFF              /* 0x28 user code64,   DPL3, A = 1      */
        /* 0x30 available 64-bit TSS (type 9: bit 40 = 1), base K_TSS_PA, limit K_TSS_LIMIT */
        .quad   (K_TSS_LIMIT & 0xFFFF) | ((K_TSS_PA & 0xFFFFFF) << 16) | (0x89 << 40) | (((K_TSS_LIMIT >> 16) & 0xF) << 48) | (((K_TSS_PA >> 24) & 0xFF) << 56)
        .quad   0

        .balign 8
gdtr32:
        .word   GDT_BYTES - 1
        .long   K_GDT_PA
        .balign 8
gdtr64:
        .word   GDT_BYTES - 1
        .quad   K_GDT_PA
        .balign 8
idtr64:
        .word   K_IDT_ENTRIES * 16 - 1
        .quad   K_IDT_PA

        .section .data
        .balign 8
        .globl  boot_mb_magic, boot_mb_info
boot_mb_magic:
        .long   0
boot_mb_info:
        .long   0

        /* Preserve the merged core string pool and ramfs relocations.
         * These strings have no executable parser or launch path. */
        .section .rodata.str1.1, "aMS", @progbits, 1
        .asciz "p1", "p2", "seed=", "tsc_mhz=", "epoch="

        .section .boot32, "ax"
/* Still in 32-bit compatibility mode. Keep the short-lived IDT disjoint
 * from the final one throughout its construction. The IDTR limit exposes
 * just three entries, vector 2 uses the current kernel stack until IST2.
 * long_entry clears this scratch after the permanent LIDT. */
        .code32
        .type   boot_load_tables, @function
boot_load_tables:
        movl    $K_KSTACK_BOTTOM, %edi
        xorl    %eax, %eax
        movl    $12, %ecx
        rep stosl
        /* EDI points to the six-byte IDTR just beyond the three gates. */
        movw    $47, (%edi)
        movl    $K_KSTACK_BOTTOM, 2(%edi)
        movl    $isr_stub_table, %eax
        movl    16(%eax), %eax
        movw    %ax, -16(%edi)
        movl    $(0x8e000000 | KERNEL_CS), -14(%edi)
        shrl    $16, %eax
        movw    %ax, -10(%edi)
        movl    $gdtr32, %eax
        lgdt    (%eax)
        movw    $KERNEL_SS, %ax
        movw    %ax, %ss
        lidt    (%edi)
        ret
        .size   boot_load_tables, . - boot_load_tables
        .code64
