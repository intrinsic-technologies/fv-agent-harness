/* Boot only. A partial report without the end marker is invalid. */
#include "kernel.h"

#define UART_STATUS() (*(volatile uint8_t *)(uintptr_t)(K_METAL_UART + 5))
#define UART_WRITE(reg, value) (((volatile uint8_t *)(uintptr_t)K_METAL_UART)[reg] = (value))

static __attribute__((noinline)) int ready(uint8_t mask) {
    for (unsigned i = 0; i < 200000; i++) {
        uint8_t status = UART_STATUS();
        if (status == 0xff) return 0;
        if (status & mask) return 1;
    }
    return 0;
}

static char *hex(char *p, uint32_t value, unsigned digits) {
    for (unsigned i = digits; i; i--) {
        unsigned n = (value >> ((i - 1) * 4)) & 15;
        *p++ = n < 10 ? '0' + n : 'a' + n - 10;
    }
    return p;
}

static char *mac(char *p, const uint8_t addr[6]) {
    for (unsigned i = 0; i < 6; i++) p = hex(p, addr[i], 2);
    return p;
}

#define BANNER "FV metal c6i hv="
#define PLATFORM " RAM=1+252GiB modules=normalized\r\n" \
                 "PCI 2e:01.0 30:00.0 a8000000 a8004000 22fffd000000 c1:00.0 ea600000\r\n" \
                 "filter hex "
#define SUBMITTED "\r\nENA submitted hex="
#define ONLINE " online link observed RX=32 SQ/CQ TX=0/0 RX=0/1 db=1040/1044"
#define OFFLINE " offline"
#define END "\r\nBOOT LOG END\r\n"
#define APPEND(literal) do { memcpy(p, literal, sizeof(literal)-1); p += sizeof(literal)-1; } while (0)

void metal_boot_report(void) {
    /* The complete online report is 280 bytes, with no trailing NUL. */
    char buf[sizeof(BANNER "0" PLATFORM "000000000000 00000000 -> 000000000000 00000000:0000"
                    SUBMITTED "00" ONLINE END) - 1];
    _Static_assert(sizeof(OFFLINE) <= sizeof(ONLINE), "longest report");
    char *p = buf;
    APPEND(BANNER);
    p = hex(p, arch_hypervisor(), 1);
    APPEND(PLATFORM);
    /* The build keeps filter_cfg.nic_mac at zero. It is the address of an offline report. */
    p = mac(p, metal_nic.online ? metal_nic.adopted_filter.nic_mac : filter_cfg.nic_mac);
    *p++ = ' ';
    p = hex(p, filter_cfg.local_ip_be, 8);
    APPEND(" -> ");
    p = mac(p, filter_cfg.next_hop_mac);
    *p++ = ' ';
    p = hex(p, filter_cfg.provider_ip_be, 8);
    *p++ = ':';
    p = hex(p, filter_cfg.provider_port_be, 4);
    APPEND(SUBMITTED);
    p = hex(p, metal_nic.aq_tail, 2);
    if (metal_nic.online) APPEND(ONLINE);
    else APPEND(OFFLINE);
    APPEND(END);

    if (!ready(0x40)) return;
    UART_WRITE(3, 3); /* DLAB off */
    UART_WRITE(1, 0);
    UART_WRITE(3, 0x80);
    UART_WRITE(0, 1);
    UART_WRITE(1, 0);
    UART_WRITE(3, 3);
    UART_WRITE(2, 0xc7);
    UART_WRITE(4, 3);
    for (char *c = buf; c < p; c++) {
        if (!ready(0x20)) return;
        UART_WRITE(0, *c);
    }
    (void)ready(0x40);
}
