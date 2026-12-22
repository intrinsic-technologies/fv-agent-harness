OUTPUT_FORMAT(elf64-x86-64)
OUTPUT_ARCH(i386:x86-64)
ENTRY(_start)

PHDRS {
    code PT_LOAD FLAGS(5);
    ro   PT_LOAD FLAGS(4);
    data PT_LOAD FLAGS(6);
    stack PT_GNU_STACK FLAGS(6);
}

SECTIONS {
    . = 0x0000000100000000;
    .text : { KEEP(*(.text.start)) *(.text .text.* .ltext .ltext.*) } :code
    .rodata ALIGN(4096) : { *(.rodata .rodata.*) *(.lrodata .lrodata.*) KEEP(*(.service_network)) } :ro
    . = ALIGN(4096);
    .data : { *(.data .data.* .ldata .ldata.*) } :data
    .bss (NOLOAD) : { *(.bss .bss.* .lbss .lbss.* COMMON) } :data
    /DISCARD/ : { *(.comment .note.* .eh_frame*) }
}
