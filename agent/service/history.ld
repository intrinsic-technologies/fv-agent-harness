/* Keep the parser and reply code near their verified instruction addresses
 * as the history guards change. Padding is outside the function bodies. */
SECTIONS {
    .text.history : {
        . = 0x23aa - 0x239d;
        *(.text.admit)
        . = 0x2960 - 0x239d;
        *(.text.*)
    } =0x90909090
    .bss.state : { *(.bss.state) }
    .bss.history : {
        *(.bss.projection .bss.prefix .bss.batch .bss.pending .bss.used .bss.provider)
        *(.bss.ids)
        *(.bss.seen)
    }
}
