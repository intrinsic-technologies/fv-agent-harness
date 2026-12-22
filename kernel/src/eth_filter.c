/*
 * eth_filter.c: ring-0 egress packet filter. It decides Kernel.Spec.PacketFilter.allowedFrame
 * (proofs/Kernel/Spec/PacketFilter.lean). struct FilterCfg is declared in kernel.h; the
 * `filter_cfg` block lives in the data-only boot/boot_cfg.c object (.rodata.metal.filter),
 * so MAC / IP / port changes touch zero .text bytes.
 *   - 54 <= len <= 1514 (pre-padding, pre-FCS)
 *   - Eth[0..6] == next_hop_mac, Eth[6..12] == nic_mac, EtherType == 0x0800
 *   - IPv4: byte 14 == 0x45, totalLen >= 40, 14 + totalLen == len, (flags_frag & 0x3FFF) == 0,
 *           proto == 6, srcIp == local_ip, dstIp == provider_ip, header checksum == 0
 *   - TCP:  5 <= dataOffset, 4*dataOffset <= totalLen - 20, dstPort == provider_port,
 *           TCP checksum (IPv4 pseudo-header) == 0
 *   - ZERO ARP, ZERO VLAN, ZERO UDP, ZERO ICMP.
 */
#include "kernel.h"

static inline uint16_t load_be16(const uint8_t *p) {
    return (uint16_t)(((uint16_t)p[0] << 8) | (uint16_t)p[1]);
}

static inline uint32_t load_be32(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
           ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

static uint32_t csum_add_bytes(uint32_t sum, const uint8_t *buf, uint32_t len) {
    uint32_t i = 0;
    while (i + 1 < len) {
        sum += load_be16(buf + i);
        i += 2;
    }
    if (i < len) {
        sum += (uint32_t)buf[i] << 8;
    }
    return sum;
}

static uint16_t csum_fold(uint32_t sum) {
    while (sum >> 16) {
        sum = (sum & 0xFFFFu) + (sum >> 16);
    }
    return (uint16_t)(~sum);
}

/* Returns 1 iff frame satisfies PacketFilter.allowedFrame cfg frame, else 0. */
uint64_t eth_filter_check(const struct FilterCfg *cfg, const uint8_t *frame, uint64_t len) {
    if (len < 54 || len > 1514) return 0;

    /* Ethernet destination & source MAC */
    for (uint32_t i = 0; i < 6; i++) {
        if (frame[i] != cfg->next_hop_mac[i]) return 0;
    }
    for (uint32_t i = 0; i < 6; i++) {
        if (frame[6 + i] != cfg->nic_mac[i]) return 0;
    }
    /* EtherType == 0x0800 (IPv4, no VLAN) */
    if (load_be16(frame + 12) != 0x0800u) return 0;

    /* IPv4 header at offset 14 */
    if (frame[14] != 0x45u) return 0; /* version=4, IHL=5 */
    uint32_t total_len = (uint32_t)load_be16(frame + 16);
    if (total_len < 40u || (uint64_t)(14u + total_len) != len) return 0;
    uint16_t flags_frag = load_be16(frame + 20);
    if ((flags_frag & 0x3FFFu) != 0u) return 0; /* MF=0, fragOffset=0 */
    if (frame[23] != 6u) return 0; /* protocol == TCP */
    if (load_be32(frame + 26) != cfg->local_ip_be) return 0;
    if (load_be32(frame + 30) != cfg->provider_ip_be) return 0;

    /* IPv4 header checksum */
    uint32_t ip_sum = csum_add_bytes(0u, frame + 14, 20u);
    if (csum_fold(ip_sum) != 0u) return 0;

    /* TCP header at offset 34 */
    uint32_t tcp_len = total_len - 20u;
    uint32_t data_off = (uint32_t)(frame[46] >> 4);
    if (data_off < 5u || (4u * data_off) > tcp_len) return 0;
    if (load_be16(frame + 36) != cfg->provider_port_be) return 0;

    /* TCP checksum over IPv4 pseudo-header + TCP segment */
    uint32_t tcp_sum = 0u;
    tcp_sum += load_be16(frame + 26);
    tcp_sum += load_be16(frame + 28);
    tcp_sum += load_be16(frame + 30);
    tcp_sum += load_be16(frame + 32);
    tcp_sum += 6u; /* protocol TCP */
    tcp_sum += tcp_len;
    tcp_sum = csum_add_bytes(tcp_sum, frame + 34, tcp_len);
    if (csum_fold(tcp_sum) != 0u) return 0;

    return 1;
}
