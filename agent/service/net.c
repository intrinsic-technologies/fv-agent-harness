#include "net.h"
#include "secure.h"
#include "../lib/sys.h"
#include "../lib/ulib.h"

struct net_stats net_stats;
const char *net_err = "";

enum { FIN = 1, SYN = 2, RST = 4, PSH = 8, ACK = 16 };
enum { MSS = 1460, RCV_CAP = 1 << 16, SND_CAP = 1 << 17, WIN_MAX = 16384 };
enum { CLOSED, SYN_SENT, ESTAB, PEER_FIN, DEAD };

static struct net_cfg cfg;
static uint8_t txf[MAX_FRAME_LEN], rxf[2048];
static uint8_t rcvbuf[RCV_CAP], sndbuf[SND_CAP];
static size_t rcv_head, rcv_len;            /* ring */
static size_t snd_len;                      /* bytes in sndbuf from snd_una (linear) */
static uint32_t snd_una, snd_nxt, rcv_nxt, iss;
static uint32_t peer_wnd;
static uint16_t peer_mss = 536, lport;
static int state = CLOSED;
static uint64_t rto_ns, rto_deadline;
static int retries;

static uint16_t csum(uint32_t sum, const uint8_t *p, size_t n) {
    for (size_t i = 0; i + 1 < n; i += 2) sum += rd_be16(p + i);
    if (n & 1) sum += (uint32_t)p[n - 1] << 8;
    while (sum >> 16) sum = (sum & 0xffff) + (sum >> 16);
    return (uint16_t)~sum;
}

static int fail(const char *why) {
    net_err = why;
    state = DEAD;
    return -1;
}

void net_setup(const struct net_cfg *c) { cfg = *c; }

static size_t rcv_window(void) {
    size_t free = RCV_CAP - rcv_len;
    return free > WIN_MAX ? WIN_MAX : free;
}

/* Build and send one segment: seq, flags, payload. */
static int send_seg(uint32_t seq, unsigned flags, const uint8_t *data, size_t len) {
    size_t opt = (flags & SYN) ? 4 : 0;
    size_t tcp_len = 20 + opt + len, ip_len = 20 + tcp_len, frame = 14 + ip_len;
    if (frame > MAX_FRAME_LEN) return fail("segment too large");
    uint8_t *f = txf;
    memcpy(f, cfg.next_hop, 6);
    memcpy(f + 6, cfg.mac, 6);
    wr_be16(f + 12, 0x0800);
    uint8_t *ip = f + 14;
    ip[0] = 0x45; ip[1] = 0;
    wr_be16(ip + 2, (uint16_t)ip_len);
    wr_be16(ip + 4, (uint16_t)net_stats.tx_frames);
    wr_be16(ip + 6, 0x4000);                 /* DF, no fragments */
    ip[8] = 64; ip[9] = 6;
    wr_be16(ip + 10, 0);
    wr_be32(ip + 12, cfg.local_ip);
    wr_be32(ip + 16, cfg.peer_ip);
    wr_be16(ip + 10, csum(0, ip, 20));
    uint8_t *t = ip + 20;
    wr_be16(t, lport);
    wr_be16(t + 2, cfg.peer_port);
    wr_be32(t + 4, seq);
    wr_be32(t + 8, (flags & ACK) ? rcv_nxt : 0);
    t[12] = (uint8_t)(((20 + opt) / 4) << 4);
    t[13] = (uint8_t)flags;
    wr_be16(t + 14, (uint16_t)rcv_window());
    wr_be16(t + 16, 0);
    wr_be16(t + 18, 0);
    if (opt) { t[20] = 2; t[21] = 4; wr_be16(t + 22, MSS); }
    if (len) memcpy(t + 20 + opt, data, len);
    uint32_t ps = (cfg.local_ip >> 16) + (cfg.local_ip & 0xffff) + (cfg.peer_ip >> 16) +
                  (cfg.peer_ip & 0xffff) + 6 + (uint32_t)tcp_len;
    wr_be16(t + 16, csum(ps, t, tcp_len));
    for (int spin = 0;; ++spin) {
        if (!(spin % 64) && !secure_available()) return fail("send deadline");
        long r = k_net_tx(f, frame);
        if (r == (long)frame) break;
        if (r == -EAGAIN && spin < 1000000) continue;
        if (r == -EACCES) {
            net_stats.filter_denials++;
            return fail("kernel egress filter refused a frame (-EACCES)");
        }
        return fail("net_tx failed");
    }
    net_stats.tx_frames++;
    net_stats.tx_bytes += len;
    return 0;
}

static void arm_rto(void) { rto_deadline = now_ns() + rto_ns; }

/* (Re)transmit whatever the peer's window allows from snd_nxt. */
static int push(void) {
    if (state != ESTAB && state != PEER_FIN) return 0;
    for (;;) {
        uint32_t inflight = snd_nxt - snd_una;
        if (inflight >= snd_len) return 0;
        uint32_t wnd = peer_wnd < 32768 ? peer_wnd : 32768;
        if (inflight >= wnd) return 0;
        size_t n = snd_len - inflight;
        if (n > peer_mss) n = peer_mss;
        if (n > wnd - inflight) n = wnd - inflight;
        if (send_seg(snd_nxt, ACK | PSH, sndbuf + inflight, n) < 0) return -1;
        if (snd_nxt == snd_una) arm_rto();
        snd_nxt += (uint32_t)n;
    }
}

static void on_ack(uint32_t ack) {
    uint32_t acked = ack - snd_una;
    if (acked == 0 || acked > snd_nxt - snd_una) return;
    memmove(sndbuf, sndbuf + acked, snd_len - acked);
    snd_len -= acked;
    snd_una = ack;
    retries = 0;
    rto_ns = 200000000ULL;
    if (snd_una != snd_nxt) arm_rto();
}

/* Drain received frames and run the retransmission timer. Returns -1 on a fatal error. */
static int poll_once(void) {
    /* This also bounds waits within a send when the peer window is closed. */
    if (!secure_available()) return fail("poll deadline");
    for (int k = 0; k < 64; ++k) {
        long n = k_net_rx(rxf, sizeof(rxf));
        if (n == -EAGAIN || n == 0) break;
        if (n < 0) return fail("net_rx failed");
        net_stats.rx_frames++;
        const uint8_t *ip = rxf + 14;
        if (n < 54 || rd_be16(rxf + 12) != 0x0800 || (ip[0] >> 4) != 4 || ip[9] != 6 ||
            rd_be32(ip + 12) != cfg.peer_ip || rd_be32(ip + 16) != cfg.local_ip) {
            net_stats.rx_ignored++;
            continue;
        }
        size_t ihl = (size_t)(ip[0] & 15) * 4, ip_len = rd_be16(ip + 2);
        if (ip_len + 14 > (size_t)n || ihl < 20 || ip_len < ihl + 20) { net_stats.rx_ignored++; continue; }
        const uint8_t *t = ip + ihl;
        size_t tcp_len = ip_len - ihl, doff = (size_t)(t[12] >> 4) * 4;
        if (rd_be16(t) != cfg.peer_port || rd_be16(t + 2) != lport || doff < 20 || doff > tcp_len) {
            net_stats.rx_ignored++;
            continue;
        }
        uint32_t seq = rd_be32(t + 4), ack = rd_be32(t + 8);
        unsigned fl = t[13];
        const uint8_t *data = t + doff;
        size_t dlen = tcp_len - doff;
        if (fl & RST) return fail("the TCP peer reset connection");
        if (state == SYN_SENT) {
            if ((fl & (SYN | ACK)) == (SYN | ACK) && ack == iss + 1) {
                for (size_t o = 20; o + 4 <= doff; ) {      /* MSS option */
                    if (t[o] == 0) break;
                    if (t[o] == 1) { ++o; continue; }
                    if (t[o] == 2 && t[o + 1] == 4) peer_mss = rd_be16(t + o + 2);
                    if (t[o + 1] < 2) break;
                    o += t[o + 1];
                }
                if (!peer_mss) return fail("invalid TCP segment size");
                if (peer_mss > MSS) peer_mss = MSS;
                rcv_nxt = seq + 1;
                snd_una = snd_nxt = ack;
                peer_wnd = rd_be16(t + 14);
                state = ESTAB;
                if (send_seg(snd_nxt, ACK, 0, 0) < 0) return -1;
            }
            continue;
        }
        if (!(fl & ACK)) continue;
        peer_wnd = rd_be16(t + 14);
        on_ack(ack);
        if (dlen || (fl & FIN)) {
            if (seq != rcv_nxt) {                            /* out of order or duplicate */
                net_stats.dup_acks++;
                if (send_seg(snd_nxt, ACK, 0, 0) < 0) return -1;
                continue;
            }
            if (dlen > RCV_CAP - rcv_len) dlen = RCV_CAP - rcv_len;   /* beyond our window */
            for (size_t i = 0; i < dlen; ++i) rcvbuf[(rcv_head + rcv_len + i) % RCV_CAP] = data[i];
            rcv_len += dlen;
            rcv_nxt += (uint32_t)dlen;
            net_stats.rx_bytes += dlen;
            if ((fl & FIN) && state == ESTAB) {
                rcv_nxt++;
                state = PEER_FIN;
            }
            if (send_seg(snd_nxt, ACK, 0, 0) < 0) return -1;
        }
    }
    if (snd_una != snd_nxt && now_ns() >= rto_deadline) {   /* go-back-N retransmission */
        if (++retries > 12) return fail("TCP peer did not acknowledge (retry limit reached)");
        net_stats.retransmits++;
        snd_nxt = snd_una;
        rto_ns = rto_ns * 2 > 4000000000ULL ? 4000000000ULL : rto_ns * 2;
        arm_rto();
        if (push() < 0) return -1;
    }
    return push();
}

int net_connect(uint64_t timeout_ms) {
    uint8_t r[6];
    if (k_getrandom(r, sizeof(r), 0) != (long)sizeof(r)) return fail("no randomness");
    lport = (uint16_t)(49152 + (rd_be16(r) % 16000));
    iss = rd_be32(r + 2);
    rcv_head = rcv_len = snd_len = 0;
    peer_mss = 536;
    peer_wnd = 0;
    snd_una = snd_nxt = iss;
    state = SYN_SENT;
    retries = 0;
    rto_ns = 200000000ULL;
    uint64_t deadline = now_ns() + timeout_ms * 1000000ULL, resend = 0;
    while (state == SYN_SENT) {
        uint64_t now = now_ns();
        if (now >= deadline) return fail("TCP peer SYN-ACK timeout.");
        if (now >= resend) {
            if (send_seg(iss, SYN, 0, 0) < 0) return -1;
            if (resend) net_stats.retransmits++;
            resend = now + 1000000000ULL;
        }
        if (poll_once() < 0) return -1;
    }
    return state == ESTAB ? 0 : -1;
}

void net_close(void) {
    if (state == ESTAB || state == PEER_FIN) {
        uint64_t until = now_ns() + 2000000000ULL;
        while (snd_una != snd_nxt && now_ns() < until && poll_once() == 0) {
        }
        /* The send buffer tracks data bytes only. Close after draining and
         * handing off FIN. The service never resumes this TCP connection. */
        if (state != DEAD && !snd_len) (void)send_seg(snd_nxt, FIN | ACK, 0, 0);
    }
    state = CLOSED;
}

long xport_send(const uint8_t *p, size_t n) {
    if (state != ESTAB && state != PEER_FIN) return -1;
    size_t done = 0;
    while (done < n) {
        size_t room = SND_CAP - snd_len, c = n - done;
        if (c > room) c = room;
        memcpy(sndbuf + snd_len, p + done, c);
        snd_len += c;
        done += c;
        if (push() < 0) return -1;
        while (snd_len == SND_CAP) {
            if (poll_once() < 0) return -1;
        }
    }
    return (long)n;
}

long xport_recv(uint8_t *p, size_t cap, uint64_t timeout_ms) {
    uint64_t deadline = now_ns() + timeout_ms * 1000000ULL;
    for (;;) {
        if (rcv_len) {
            size_t was_win = rcv_window(), n = rcv_len < cap ? rcv_len : cap;
            for (size_t i = 0; i < n; ++i) p[i] = rcvbuf[(rcv_head + i) % RCV_CAP];
            rcv_head = (rcv_head + n) % RCV_CAP;
            rcv_len -= n;
            if (was_win < MSS && rcv_window() >= MSS) send_seg(snd_nxt, ACK, 0, 0);  /* window update */
            return (long)n;
        }
        if (state == PEER_FIN) return 0;
        if (state == DEAD || state == CLOSED) return -1;
        if (poll_once() < 0) return -1;
        if (now_ns() >= deadline) {
            net_err = "receive timeout";
            return -1;
        }
    }
}
