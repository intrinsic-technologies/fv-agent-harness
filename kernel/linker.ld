/* Multiboot1 loads the flat file image. All PT_LOADs share the same
 * file offset bias. Freeze the runtime core and isolate metal changes. */
OUTPUT_FORMAT("elf64-x86-64")
ENTRY(_start32)
PHDRS {
    text PT_LOAD FLAGS(5);
    rodata PT_LOAD FLAGS(4);
    data PT_LOAD FLAGS(6);
}

SECTIONS {
    . = 0x200000;
    __image_start = .;
    .multiboot : { KEEP(*(.multiboot)) } :text
    .boot32 : { *(.boot32) } :text
    .boot.text : { *(.boot.text) } :text
    ASSERT(. <= 0x200a20, "boot prefix overlaps dispatch")
    .text.dispatch 0x200a20 : { *(.text.dispatch_target) } :text
    .text.early 0x200c70 : {
        */syscall.o(.text)
        */proc.o(.text)
        . = 0x201340;
        *(.text.sys_munmap)
        . = 0x2013a0;
        *(.text.proc_tail)
        . = 0x201e60;
        *(.text.idle_poll_once)
        . = 0x201f00;
        *(.text.idle_poll_head)
        . = 0x201f30;
        *(.text.schedule_and_load)
        . = 0x2020a0;
        *(.text.sched_first .text.proc_save_tf)
        */file.o(.text.fd)
        . = 0x2023c0;
        */file.o(.text)
    } :text
    ASSERT(. <= 0x203250, "early core overlaps ramfs")
    .text 0x203250 : {
        */ramfs.o(.text)
        *(.text.slot_pml4)
        *(.text.slot_init)
        . = 0x205340;
        */paging.o(.text)
        /* Preserve every call target used from outside paging.o. */
        . = 0x2056b0;
        *(.text.user_va_to_pa)
        . = 0x205760;
        *(.text.user_copy_image)
        . = 0x205890;
        *(.text.uaccess_ok)
        . = 0x205970;
        *(.text.copy_from_user)
        . = 0x205b90;
        *(.text.copy_to_user)
        . = 0x205db0;
        *(.text.copy_str_from_user)
        . = 0x205f00;
        */elf.o(.text)
        */eth_filter.o(.text)
        */chacha20.o(.text)
        */clock.o(.text)
        */lib.o(.text)
        */trap.o(.text)
        */arch.o(.text)
        . = 0x207560;
        */ingress_filter.o(.text)
        */tx_budget.o(.text)
    } :text
    ASSERT(. == 0x207830, "pinned text extent changed")
    .text.huge 0x207830 : {
        *(.text.huge)
    } :text
    ASSERT(. <= 0x208000, "huge paging text overlaps metal entry")
    .text.metal 0x208000 : {
        */main.o(.text)
        */syscall.o(.text.metal)
        */proc.o(.text.metal)
        */file.o(.text.metal)
        *(.text.paging_init)
        . = 0x208ac7;
        *(.text.metal)
        . = 0x208bea;
        *(.text.start_page)
        */nic_ena.o(.text)
        */console.o(.text)
        */prepare.o(.text)
        . = 0x20ae70;
        */metal_entry.o(.text)
        */pci.o(.text)
        *(.text)
    } :text
    ASSERT(. == 0x20b704, "pinned metal text extent changed")
    .text.huge_proc 0x20b710 : { *(.text.huge_proc) } :text
    ASSERT(. <= 0x20c000, "huge memory operations overlap read-only data")

    .rodata 0x20c000 : {
        */ramfs.o(.rodata.str1.1)
        */boot_handoff.o(.rodata.str1.1)
        */proc.o(.rodata)
        */boot_handoff.o(.rodata)
        */trap.o(.rodata)
        */next_limits.o(.rodata)
    } :rodata
    ASSERT(. == 0x20c3b8, "core rodata extent changed")
    .rodata.metal : {
        KEEP(*(.rodata.metal.filter))
        *(.rodata .rodata.*)
    } :rodata
    ASSERT(. <= 0x20d000, "metal constants overlap writable data")

    .data 0x20d000 : {
        KEEP(*(.data.bootcfg.layout))
        . = 0x20d1f0;
        *(.data)
    } :data
    __load_end = .;
    .bss (NOLOAD) : { *(.bss COMMON) } :data
    ASSERT(. == 0x62a998, "core BSS extent changed")
    .bss.nic 0x62a9c0 (NOLOAD) : { *(.bss.nic) } :data
    . = ALIGN(4096);
    __bss_end = .;
    ASSERT(__bss_end <= 0x800000, "kernel overlaps canonical MBI")
    ASSERT(mb_header == 0x200000 && _start32 == 0x200020, "Multiboot header or entry moved")
    ASSERT(syscall_dispatch == 0x200c70 && sched_first == 0x2020a0 &&
           fd_lookup == 0x2020e0 && pipe_create == 0x2023c0, "early core moved")
    ASSERT(ramfs_perm == 0x203250 && slot_pml4 == 0x2050b0 && paging_flush == 0x205340 &&
           syscall_entry == 0x207070 && eth_ingress_check == 0x207560 &&
           tx_budget_charge == 0x2077e0, "runtime core moved")
    ASSERT(fx_canonical == 0x20c040 && isr_stub_table == 0x20c2a8 &&
           tx_limit_frames == 0x20c3a8 && tx_limit_bytes == 0x20c3b0, "core constants moved")
    ASSERT(boot_layout == 0x20d000 && cur_slot == 0x20d1f0 &&
           boot_mb_magic == 0x20d208 && boot_mb_info == 0x20d20c &&
           __load_end == 0x20d210, "core data moved")
    ASSERT(procs == 0x20d210 && ofiles == 0x211d60 && pipes == 0x212960 &&
           inodes == 0x222ae0 && tx_used_frames == 0x62a988 &&
           tx_used_bytes == 0x62a990, "core BSS moved")
    ASSERT(metal_nic == 0x62a9c0 && SIZEOF(.bss.nic) == 48 &&
           (metal_nic & 63) == 0, "NIC state layout changed")
    ASSERT(ADDR(.text.metal) % 4096 == 0 && ADDR(.rodata) % 4096 == 0 &&
           ADDR(.data) % 4096 == 0 && __bss_end % 4096 == 0,
           "image boundary alignment")
    .symtab 0 : { *(.symtab) }
    .shstrtab 0 : { *(.shstrtab) }
    .strtab 0 : { *(.strtab) }
    /DISCARD/ : { *(.comment*) *(.eh_frame*) *(.note*) }
}
