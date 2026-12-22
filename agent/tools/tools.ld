OUTPUT_FORMAT(elf64-x86-64)
OUTPUT_ARCH(i386:x86-64)
ENTRY(_start)

PHDRS {
    code PT_LOAD FLAGS(5);
    ro   PT_LOAD FLAGS(4);
    data PT_LOAD FLAGS(6);
    compiler PT_LOAD FLAGS(4);
    stack PT_GNU_STACK FLAGS(6);
}

SECTIONS {
    . = 0x0000000100000000;
    .text : { KEEP(*(.text.start)) *(.text .text.* .ltext .ltext.*) } :code
    .rodata ALIGN(4096) : {
        *(SORT_BY_NAME(.literal.*))
        *(.rodata .rodata.*)
        /* ProcessToolsLaunch reads the first three segments at fixed
           offsets. Retain the old workspace extent so that .data still
           starts at file offset 0xd000 and virtual address 0x10000c000. */
        . = MAX(., ADDR(.rodata) + 0x8670);
    } :ro
    . = ALIGN(4096);
    .data : { *(.data .data.* .ldata .ldata.*) } :data
    .bss (NOLOAD) : { *(.bss .bss.* .lbss .lbss.* COMMON) } :data
    /* Place TinyCC after the tools buffers so its size cannot affect
       any RIP-relative operand in .text. The pinned workspace maps the
       compiler at 0x100047000. The intervening .bss has no file bytes,
       so the fourth PT_LOAD starts at file offset 0xe000. */
    .compiler ALIGN(4096) : { *(.lrodata.compiler) } :compiler
    /DISCARD/ : { *(.comment .note.* .eh_frame*) }
}
