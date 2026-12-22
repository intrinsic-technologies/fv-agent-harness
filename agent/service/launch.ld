/* Reserve the original interval from erase to post in service.elf so
 * changing startup does not move the remaining verified entry points. */
SECTIONS {
    .text.launch : {
        *(.text.*)
        . = 0x1a82 - 0x18cc;
    } =0x90909090
}
