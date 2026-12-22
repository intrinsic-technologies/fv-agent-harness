/* net.h: ring-3 TCP/IPv4 client over the kernel's raw frame syscalls (net_tx / net_rx).
 * Every frame the service sends must pass the kernel's egress filter (eth_filter.c): next-hop MAC,
 * the NIC MAC, local IP -> provider IP, TCP to the provider port, exact IPv4 length, valid
 * checksums, no fragments, no ARP/UDP/ICMP. ARP is never sent: the next hop is static. */
#ifndef METAL_NET_H
#define METAL_NET_H
#include <stddef.h>
#include <stdint.h>

struct net_cfg {
    uint8_t mac[6], next_hop[6];
    uint32_t local_ip, peer_ip;     /* host order */
    uint16_t peer_port;
};

struct net_stats {
    uint64_t tx_frames, rx_frames, rx_ignored, retransmits, dup_acks, tx_bytes, rx_bytes;
    uint64_t filter_denials;
};
extern struct net_stats net_stats;
extern const char *net_err;

void net_setup(const struct net_cfg *c);
int net_connect(uint64_t timeout_ms);        /* 0 or -1 (net_err) */
void net_close(void);                        /* FIN, then forget the connection */

/* Transport callbacks used by Mbed TLS. */
long xport_send(const uint8_t *p, size_t n);
long xport_recv(uint8_t *p, size_t cap, uint64_t timeout_ms);
#endif
