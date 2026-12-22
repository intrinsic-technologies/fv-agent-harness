/* Fixed pre-entry configuration transactions. No bridge, UART or other
 * function is ever written. The hardware contract must supply a quiescent
 * endpoint and exclusive upstream routing of the recorded apertures. */
#include "kernel.h"

enum { BRIDGE = 0x2e08, NIC = K_METAL_NIC_BDF, UART = 0xc100 };
#define BAR1 0xa8004000u
#define BAR2 0x22fffd000000ULL
_Static_assert((K_METAL_BAR0 | BAR1) % K_METAL_BAR_SIZE == 0 &&
               K_METAL_BAR0 + K_METAL_BAR_SIZE <= BAR1 &&
               BAR1 + K_METAL_BAR_SIZE <= 0xa8200000, "memory window");
_Static_assert(BAR2 % 0x400000 == 0 && BAR2 + 0x400000 <= 0x22fffe000000ULL &&
               BAR2 + 0x400000 <= (1ULL << 46), "64-bit prefetchable aperture");

static uint32_t read_cfg(unsigned bdf, unsigned reg) {
    arch_outl(PCI_CFG_ADDR, PCI_CFG_ENABLE | (bdf << 8) | reg);
    return arch_inl(PCI_CFG_DATA);
}

static void write_bar(unsigned i, uint32_t value) {
    arch_outl(PCI_CFG_ADDR, PCI_CFG_ENABLE | (NIC << 8) | (0x10 + i * 4));
    arch_outl(PCI_CFG_DATA, value);
}

static void command(unsigned value) {
    arch_outl(PCI_CFG_ADDR, PCI_CFG_ENABLE | (NIC << 8) | 4);
    arch_outw(PCI_CFG_DATA, value); /* do not echo W1C status bits */
}

static int topology(void) {
    if (read_cfg(NIC, 0) != 0xec201d0f || read_cfg(BRIDGE, 0) != 0xbec21d0f ||
        read_cfg(UART, 0) != 0x82501d0f) return 0;
    if ((read_cfg(NIC, 8) >> 8) != 0x020000 || (read_cfg(NIC, 12) & 0xff0000) ||
        (read_cfg(NIC, 4) & 0xffff) != 0 ||
        (read_cfg(BRIDGE, 8) >> 16) != 0x0604 ||
        (read_cfg(BRIDGE, 12) & 0x7f0000) != 0x010000 ||
        (read_cfg(BRIDGE, 4) & 6) != 6 || (read_cfg(BRIDGE, 0x18) & 0xffffff) != 0x30302e ||
        read_cfg(BRIDGE, 0x20) != 0xa810a800 || read_cfg(BRIDGE, 0x24) != 0xfdf1fd01 ||
        read_cfg(BRIDGE, 0x28) != BAR2 >> 32 || read_cfg(BRIDGE, 0x2c) != BAR2 >> 32 ||
        (read_cfg(UART, 8) >> 16) != 0x0700 || (read_cfg(UART, 12) & 0x7f0000) ||
        !(read_cfg(UART, 4) & PCI_CMD_MEM) || read_cfg(UART, 0x10) != K_METAL_UART)
        return 0;
    /* The bridge forwards exactly one bus. Require a single-function
     * endpoint and no other device claiming this downstream bus. */
    for (unsigned dev = 1; dev < 32; dev++)
        if ((read_cfg(NIC + dev * 8, 0) & 0xffff) != 0xffff) return 0;
    return 1;
}

static int match_bars(const uint32_t expected[6]) {
    for (unsigned i = 0; i < 6; i++)
        if (read_cfg(NIC, 0x10 + i * 4) != expected[i]) return 0;
    return 1;
}

static void set_bars(const uint32_t values[6]) {
    for (unsigned i = 0; i < 6; i++) write_bar(i, values[i]);
}

int metal_pci_init(void) {
    static const uint32_t reset[] = {0, 0, 12, 0, 0, 0};
    static const uint32_t mask[] = {0xffffe000, 0xffffe000, 0xffc0000c, UINT32_MAX, 0, 0};
    static const uint32_t placed[] = {K_METAL_BAR0, BAR1, (uint32_t)BAR2 | 12, BAR2 >> 32, 0, 0};
    if (!topology() || !match_bars(reset)) return 0;

    for (unsigned i = 0; i < 6; i++) write_bar(i, UINT32_MAX);
    int size_ok = match_bars(mask);
    set_bars(reset);
    if (!match_bars(reset) || !size_ok) return 0;

    set_bars(placed);
    if (match_bars(placed)) {
        command(PCI_CMD_MEM | PCI_CMD_MASTER);
        if ((read_cfg(NIC, 4) & 0xffff) == (PCI_CMD_MEM | PCI_CMD_MASTER)) return 1;
        command(0);
        if (read_cfg(NIC, 4) & 7) return 0; /* never move an enabled BAR */
    }
    set_bars(reset);
    return 0;
}
