/* Multiboot layout and bounded input parsers used by boot/prepare.S. */
#include "../src/kernel.h"

extern uint8_t __bss_end[], __load_end[];
enum {
    MBI = 0x800000, MODS = 0x802000,
    STAGE = 0x803000, P1 = 0x900000, P2 = 0xb00000, CORE = 0xd00000,
    ELF_MAX = 0x180000, LOW_END = 0x40000000, MAP_MAX = 4096, CMD_MAX = 256
};
struct module { uint32_t start, end, string, reserved; };
struct info {
    uint32_t flags, unused[3], cmd, count, mods, symbols[4], map_len, map;
};
struct __attribute__((packed)) entry { uint32_t len; uint64_t base, size; uint32_t kind; };
struct span { uint32_t lo, hi; };
_Static_assert(sizeof(struct info) == 52 && sizeof(struct module) == 16 &&
               sizeof(struct entry) == 24, "Multiboot 1 wire sizes");
_Static_assert(STAGE + PAGE_SIZE <= P1 && P1 + ELF_MAX <= P2 &&
               P2 + ELF_MAX <= CORE && CORE + ELF_MAX <= K_BOOT_BASE, "loader windows");

/* A single, bounded input interval, avoiding the image and all live tables.
 * GRUB can put modules at 1 MiB or immediately after the kernel. */
int safe_span(uint32_t lo, uint32_t size, struct span *s) {
    if (!size || lo < PAGE_SIZE || lo >= LOW_END || size > LOW_END - lo) return 0;
    *s = (struct span){ lo, lo + size };
    return s->hi <= 0x9e000 ||
           (lo >= 0x100000 && s->hi <= KERNEL_PHYS_BASE) ||
           (lo >= (uintptr_t)__bss_end && s->hi <= K_BOOT_BASE) ||
           lo >= PT_PHYS_BASE + 0x20000000;
}

/* Accept the disk builder's optional filename, fixed clock token, optional
 * canonical uint64 epoch and required lowercase seed. No unparsed tail. */
int parse_params(struct metal_boot_params *out, const char *s, unsigned n) {
    if (n >= 17 && !memcmp(s, "/boot/kernel.elf ", 17)) { s += 17; n -= 17; }
    if (n >= 13 && !memcmp(s, "tsc_mhz=2900 ", 13)) { s += 13; n -= 13; }
    uint64_t epoch = 0;
    if (n >= 6 && !memcmp(s, "epoch=", 6)) {
        unsigned i = 6;
        while (i < n && s[i] >= '0' && s[i] <= '9') {
            unsigned digit = s[i] - '0';
            if (epoch > UINT64_MAX / 10 || (epoch == UINT64_MAX / 10 && digit > 5)) return 0;
            epoch = epoch * 10 + digit;
            i++;
        }
        if (i == 6 || (i > 7 && s[6] == '0') || i == n || s[i] != ' ') return 0;
        s += i + 1;
        n -= i + 1;
    }
    if (n != 69 || memcmp(s, "seed=", 5)) return 0;
    for (unsigned i = 0; i < 32; i++) {
        unsigned value = 0;
        for (unsigned j = 0; j < 2; j++) {
            char c = s[5 + 2*i + j];
            value <<= 4;
            if (c >= '0' && c <= '9') value |= c - '0';
            else if (c >= 'a' && c <= 'f') value |= c - 'a' + 10;
            else return 0;
        }
        out->seed[i] = value;
    }
    out->epoch_sec = epoch;
    return 1;
}
