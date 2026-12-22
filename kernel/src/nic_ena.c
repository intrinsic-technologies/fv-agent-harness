/* Polling ENA driver for the fixed c6i.metal PCI and coherent DMA layout. */
#include "kernel.h"
#include "../include/ena_defs.h"

enum { ADMIN_DEPTH = 32, IO_DEPTH = 256, RX_SLOTS = 32, TX_SLOTS = 1, BUF_SIZE = 2048 };
#define DMA_BASE DMA_PHYS_BASE
#define DMA_MMIO (DMA_BASE + 0x0000)
#define DMA_AQ   (DMA_BASE + 0x1000)
#define DMA_ACQ  (DMA_BASE + 0x2000)
#define DMA_TXCQ (DMA_BASE + 0x3000)
#define DMA_TXSQ (DMA_BASE + 0x4000)
#define DMA_RXCQ (DMA_BASE + 0x5000)
#define DMA_RXSQ (DMA_BASE + 0x6000)
#define DMA_AENQ (DMA_BASE + 0x7000)
#define DMA_HOST (DMA_BASE + 0x8000)
#define DMA_RSS  (DMA_BASE + 0x9000)
#define RXBUF_OFFSET 0x10000u
#define DMA_RXBUF (DMA_BASE + RXBUF_OFFSET)
#define DMA_TXBUF (DMA_RXBUF + RX_SLOTS * BUF_SIZE)
#define DMA_END   (DMA_TXBUF + TX_SLOTS * PAGE_SIZE)
#define DMA_USED  (DMA_END - DMA_BASE)
#define BAR0 K_METAL_BAR0
#define TX_SQ_DB 0x1040
#define RX_SQ_DB 0x1044
#define ADMIN_TIMEOUT_NS 3000000000ULL
#define ADMIN_POLL_LIMIT 400000000u
#define STATUS_POLL_LIMIT 400000000u
#define RD_POLL_LIMIT 40000000u
#define LINK_POLL_LIMIT 100000000u
#define TX_POLL_NS 10000000ULL
#define TX_POLL_LIMIT 1000000u

_Static_assert(DMA_TXBUF == 0x01620000 && DMA_END == 0x01621000, "one TX page");
_Static_assert(DMA_USED <= DMA_PHYS_SIZE && DMA_END < HIGH_DIRECT_PA, "identity DMA");
_Static_assert(ENA_BAR_SIZE == K_METAL_BAR_SIZE && RX_SQ_DB + 4 <= ENA_BAR_SIZE &&
               TX_SQ_DB < RX_SQ_DB && !((TX_SQ_DB | RX_SQ_DB) & 3), "BAR0 doorbells");
_Static_assert(ADMIN_DEPTH * 64 <= PAGE_SIZE && IO_DEPTH * 16 <= PAGE_SIZE, "ring allocation");
_Static_assert(RX_SLOTS < IO_DEPTH && MAX_FRAME_LEN <= BUF_SIZE, "usable queue capacity");

static inline void *dma_ptr(uint64_t pa) { return (void *)(uintptr_t)pa; }

enum boot_result { COLD, STARTING, RESET_FAILED, ADMIN_FAILED, LINK_FAILED, ACTIVE, ADOPTED };
struct metal_nic_state metal_nic __attribute__((section(".bss.nic"), aligned(64)));
_Static_assert(sizeof(metal_nic) == 48 && sizeof(metal_nic.online) == 4, "NIC state ABI");
#define FIELD(member, off, bytes) \
    _Static_assert(offsetof(struct metal_nic_state, member) == off && \
                   sizeof(metal_nic.member) == bytes, #member " ABI"); \
    __asm__(".globl metal_nic." #member "\n.type metal_nic." #member ",@object\n" \
            ".set metal_nic." #member ",metal_nic+" #off "\n.size metal_nic." #member "," #bytes)
FIELD(adopted_filter, 0, 24);
FIELD(online, 24, 4);
FIELD(boot_result, 28, 4);
FIELD(aq_tail, 32, 2);
FIELD(read_seq, 34, 2);
FIELD(tx_head, 36, 2);
FIELD(tx_tail, 38, 2);
FIELD(rx_head, 40, 2);
FIELD(rx_tail, 42, 2);
FIELD(enabled_groups, 44, 4);
#undef FIELD

/* With WB coherent DMA and UC MMIO, x86 orders these accesses in hardware. */
static inline void dma_barrier(void) { __asm__ volatile("" ::: "memory"); }
static inline uint32_t slot(uint16_t n, uint32_t depth) { return n & (depth - 1u); }
static inline uint32_t phase(uint16_t n, uint32_t depth) { return (n & depth) == 0; }

static inline volatile uint32_t *reg(uint32_t off) {
    return (volatile uint32_t *)(uintptr_t)(BAR0 + off);
}

static void wr(uint32_t off, uint32_t v) {
    *reg(off) = v;
}

static void wr_addr(uint32_t off, uint64_t addr) {
    wr(off, (uint32_t)addr);
    wr(off + 4, (uint32_t)(addr >> 32));
}

static uint32_t rd(uint16_t off) {
    volatile struct ena_mmio_read_resp *resp = dma_ptr(DMA_MMIO);
    uint16_t id = ++metal_nic.read_seq;
    resp->req_id = (uint16_t)~id;
    dma_barrier();
    wr(ENA_MMIO_REG_READ, ((uint32_t)off << 16) | id);
    uint64_t start = clock_now_ns();
    for (uint32_t i = 0; i < RD_POLL_LIMIT; i++) {
        if (resp->req_id == id) {
            dma_barrier();
            return resp->reg_off == off ? resp->reg_val : UINT32_MAX;
        }
        if (clock_now_ns() - start >= 200000000ULL) break;
    }
    return UINT32_MAX;
}

static int wait_status(uint32_t mask, uint32_t expected, uint64_t timeout_ns) {
    uint64_t start = clock_now_ns();
    for (uint32_t i = 0; i < STATUS_POLL_LIMIT; i++) {
        uint32_t status = rd(ENA_DEV_STS);
        if (status == UINT32_MAX) return 0;
        if ((status & mask) == expected) return 1;
        if (clock_now_ns() - start >= timeout_ns) break;
    }
    return 0;
}

static int reset_device(void) {
    wr_addr(ENA_MMIO_RESP_LO, DMA_MMIO);
    if (rd(ENA_CAPS) != 0x3028) return 0;
    const uint64_t reset_ns = 2000000000ULL;
    if (!wait_status(ENA_STS_READY, ENA_STS_READY, reset_ns)) return 0;
    wr(ENA_DEV_CTL, ENA_CTL_RESET);
    wr_addr(ENA_MMIO_RESP_LO, DMA_MMIO);
    if (!wait_status(ENA_STS_RESET_IN_PROGRESS, ENA_STS_RESET_IN_PROGRESS, reset_ns)) return 0;
    wr(ENA_DEV_CTL, 0);
    return wait_status(ENA_STS_RESET_IN_PROGRESS | ENA_STS_READY, ENA_STS_READY, reset_ns);
}

/* One outstanding admin command. ENA starts every SQ and CQ at phase one. */
__attribute__((noinline))
static int admin_submit(struct ena_admin_aq_entry *a, struct ena_admin_acq_entry *reply,
                        uint64_t timeout_ns, uint32_t poll_limit) {
    uint16_t idx = slot(metal_nic.aq_tail, ADMIN_DEPTH);
    uint8_t owner = (uint8_t)phase(metal_nic.aq_tail, ADMIN_DEPTH);
    a->command_id = idx;
    a->flags = (a->flags & ~1u) | owner; /* preserve indirect control data */
    volatile struct ena_admin_aq_entry *sq = dma_ptr(DMA_AQ);
    sq[idx].command_id = idx;
    sq[idx].opcode = a->opcode;
    for (unsigned i = 0; i < 15; ++i) sq[idx].raw[i] = a->raw[i];
    dma_barrier();
    sq[idx].flags = a->flags;
    dma_barrier();
    wr(ENA_AQ_DB, ++metal_nic.aq_tail);
    volatile struct ena_admin_acq_entry *c = dma_ptr(DMA_ACQ);
    uint64_t start = clock_now_ns();
    for (uint32_t i = 0; i < poll_limit; i++) {
        if ((c[idx].flags & 1u) == owner) {
            dma_barrier();
            *reply = c[idx];
            return reply->command_id == idx && reply->flags == owner &&
                   !reply->status && !reply->extended_status;
        }
        if (clock_now_ns() - start >= timeout_ns) break;
    }
    return 0;
}

static struct ena_common_mem_addr mem_addr(uint64_t pa) {
    return (struct ena_common_mem_addr){ (uint32_t)pa, (uint16_t)(pa >> 32), 0 };
}

static int boot_submit(struct ena_admin_aq_entry *cmd, struct ena_admin_acq_entry *reply) {
    return admin_submit(cmd, reply, ADMIN_TIMEOUT_NS, ADMIN_POLL_LIMIT);
}

static int setup_rss(uint16_t rx_sq);

/* The card on c6i.metal returns SQ 0 in each direction, CQ 0/1,
 * no CQ head doorbells, and two distinct aligned SQ registers. Validate
 * before the caller can use a CQ index in a CREATE_SQ request. */
__attribute__((noinline))
static int queue_submit(struct ena_admin_aq_entry *cmd, struct ena_admin_acq_entry *reply) {
    if (!boot_submit(cmd, reply)) return 0;
    if (cmd->opcode == ENA_CREATE_CQ)
        return !reply->cq.head_db && reply->cq.idx == (cmd->cq.entry_words == 4);
    if (reply->sq.idx != 0) return 0;
    if (cmd->sq.identity == ENA_SQ_TX << 5) return reply->sq.doorbell == TX_SQ_DB;
    return reply->sq.doorbell == RX_SQ_DB && setup_rss(reply->sq.idx);
}

static int create_pair(int direction, uint64_t cq_pa, uint64_t sq_pa) {
    struct ena_admin_aq_entry cmd = { .opcode = ENA_CREATE_CQ };
    struct ena_admin_acq_entry reply;
    cmd.cq.entry_words = direction == ENA_SQ_TX ? sizeof(struct ena_eth_io_tx_cdesc) / 4 :
                                                  sizeof(struct ena_eth_io_rx_cdesc_base) / 4;
    cmd.cq.depth = IO_DEPTH;
    cmd.cq.msix_vector = UINT32_MAX; /* polling, no interrupt vector */
    cmd.cq.base = mem_addr(cq_pa);
    if (!queue_submit(&cmd, &reply) || reply.cq.actual_depth != IO_DEPTH) return 0;

    cmd = (struct ena_admin_aq_entry){ .opcode = ENA_CREATE_SQ };
    cmd.sq.identity = (uint8_t)(direction << 5);
    cmd.sq.placement_completion = ENA_PLACEMENT_HOST; /* completion per descriptor */
    cmd.sq.contiguous = ENA_SQ_CONTIGUOUS;
    cmd.sq.cq_idx = reply.cq.idx;
    cmd.sq.depth = IO_DEPTH;
    cmd.sq.base = mem_addr(sq_pa);
    return queue_submit(&cmd, &reply);
}

static void post_rx(uint16_t id) {
    volatile struct ena_eth_io_rx_desc *sq = dma_ptr(DMA_RXSQ);
    uint64_t addr = DMA_RXBUF + (uint64_t)id * BUF_SIZE;
    volatile struct ena_eth_io_rx_desc *desc = &sq[slot(metal_nic.rx_tail, IO_DEPTH)];
    desc->length = BUF_SIZE;
    desc->req_id = id;
    desc->buff_addr_lo = (uint32_t)addr;
    desc->buff_addr_hi = (uint16_t)(addr >> 32);
    /* Reserved bytes stay zero from ring initialization. */
    dma_barrier();
    desc->ctrl = ENA_RX_FIRST | ENA_RX_LAST | ENA_RX_COMP_REQ | ENA_RX_MBO |
                 phase(metal_nic.rx_tail, IO_DEPTH);
    metal_nic.rx_tail++;
}

enum { EVENT_DEPTH = 16, RSS_LOG = 7, EVENT_GROUPS = 0x1f };
_Static_assert(EVENT_DEPTH * sizeof(struct ena_event) <= PAGE_SIZE &&
               (1u << RSS_LOG) * 4 <= PAGE_SIZE && RXBUF_OFFSET >= 0xa000, "control pages");

static int set_feature(uint8_t id, uint32_t a, uint32_t b) {
    struct ena_admin_aq_entry cmd = { .opcode = ENA_SET_FEATURE };
    struct ena_admin_acq_entry reply;
    cmd.feature.feature_id = id;
    cmd.raw[4] = a;
    cmd.raw[5] = b;
    return boot_submit(&cmd, &reply);
}

_Static_assert(offsetof(struct FilterCfg, nic_mac) == 6 &&
               offsetof(struct FilterCfg, local_ip_be) == 12 &&
               offsetof(struct FilterCfg, provider_ip_be) == 16 &&
               offsetof(struct FilterCfg, provider_port_be) == 20, "filter layout");

/* The only metal writer of the supervisor filter. Never copy the template across
 * the guest field, even transiently. Each validated octet is stored once. */
static int adopt_mac(const uint8_t mac[6]) {
    uint8_t any = 0;
    for (unsigned i = 0; i < 6; ++i) any |= mac[i];
    if (metal_nic.boot_result != STARTING || !any || (mac[0] & 1)) return 0;

    memcpy(metal_nic.adopted_filter.next_hop_mac, filter_cfg.next_hop_mac, 6);
    metal_nic.adopted_filter.local_ip_be = filter_cfg.local_ip_be;
    metal_nic.adopted_filter.provider_ip_be = filter_cfg.provider_ip_be;
    metal_nic.adopted_filter.provider_port_be = filter_cfg.provider_port_be;
    volatile uint8_t *dst = metal_nic.adopted_filter.nic_mac;
    for (unsigned i = 0; i < 6; ++i) dst[i] = mac[i];
    dma_barrier();
    metal_nic.boot_result = ADOPTED;
    return 1;
}

__attribute__((noinline))
static int attributes(struct ena_admin_aq_entry *get, struct ena_admin_acq_entry *device) {
    const uint32_t required = (1u << ENA_HOST_ATTR) | (1u << ENA_AENQ_CONFIG) |
                              (1u << ENA_MTU) | (1u << ENA_RSS_TABLE);
    wr_addr(ENA_AENQ_BASE_LO, DMA_AENQ);
    wr(ENA_AENQ_CAPS, (64u << 16) | EVENT_DEPTH);
    struct ena_host_info *host = dma_ptr(DMA_HOST);
    host->os_type = 1; /* Linux-format attributes, as in our tests on c6i.metal */
    memcpy(host->distribution, "fv-agent-harness", 16);
    memcpy(host->kernel, "fv-agent-harness", 16);
    host->driver_version = 0x4b000102;
    host->spec_version = 0x0200;
    host->bdf = K_METAL_NIC_BDF;
    host->cpus = 1;
    dma_barrier();
    if (!set_feature(ENA_HOST_ATTR, (uint32_t)DMA_HOST, DMA_HOST >> 32)) return 0;

    if (!boot_submit(get, device) || device->attr.max_mtu < 1500 ||
        device->attr.phys_addr_width != 48 || device->attr.virt_addr_width != 64 ||
        (device->attr.supported_features & required) != required ||
        !adopt_mac(device->attr.mac)) return 0;
    struct ena_admin_aq_entry cmd = { .opcode = ENA_GET_FEATURE };
    struct ena_admin_acq_entry reply;
    cmd.feature.feature_id = ENA_AENQ_CONFIG;
    if (!boot_submit(&cmd, &reply)) return 0;
    metal_nic.enabled_groups = reply.raw[0] & EVENT_GROUPS;
    if (!(metal_nic.enabled_groups & 1) || !set_feature(ENA_AENQ_CONFIG, 0, metal_nic.enabled_groups)) return 0;
    wr(ENA_AENQ_HEAD_DB, EVENT_DEPTH);
    return set_feature(ENA_MTU, 1500, 0);
}

static int setup_rss(uint16_t rx_sq) {
    uint32_t *table = dma_ptr(DMA_RSS);
    for (unsigned i = 0; i < (1u << RSS_LOG); i++) table[i] = rx_sq;
    dma_barrier();
    struct ena_admin_aq_entry cmd = { .opcode = ENA_SET_FEATURE, .flags = ENA_CTRL_DATA_INDIRECT };
    struct ena_admin_acq_entry reply;
    cmd.feature.feature_id = ENA_RSS_TABLE;
    cmd.feature.control_buffer[0] = 4u << RSS_LOG;
    cmd.feature.control_buffer[1] = (uint32_t)DMA_RSS;
    cmd.feature.control_buffer[2] = DMA_RSS >> 32;
    cmd.raw[5] = RSS_LOG;
    cmd.raw[6] = UINT32_MAX;
    return boot_submit(&cmd, &reply);
}

struct link_state { uint32_t head, up; };

static int drain_events(struct link_state *link, uint32_t groups) {
    const volatile struct ena_event *q = dma_ptr(DMA_AENQ);
    uint32_t old = link->head;
    for (unsigned i = 0; i < EVENT_DEPTH; i++) {
        const volatile struct ena_event *e = &q[slot(link->head, EVENT_DEPTH)];
        uint8_t flags = e->flags;
        if ((flags & 1) != phase(link->head, EVENT_DEPTH)) break;
        dma_barrier();
        uint16_t group = e->group;
        if (flags > 1 || group >= 5 || !(groups & (1u << group)) || group == 1) return 0;
        if (group == 0) link->up = e->data[0] & 1;
        link->head++;
    }
    if (old != link->head) {
        dma_barrier();
        wr(ENA_AENQ_HEAD_DB, link->head + EVENT_DEPTH);
    }
    return 1;
}

/* The last empty sample establishes observed link-up, not a DMA fence.
 * A previously admitted event may still complete. Keep AENQ reserved. */
static int finish_link(uint32_t groups) {
    struct link_state link = {0};
    uint64_t start = clock_now_ns();
    for (unsigned i = 0; i < LINK_POLL_LIMIT; i++) {
        if (!drain_events(&link, groups)) return 0;
        if (link.up || clock_now_ns() - start >= 1000000000ULL) break;
    }
    if (!set_feature(ENA_AENQ_CONFIG, 0, 0)) {
        metal_nic.boot_result = ADMIN_FAILED;
        return 0;
    }
    if (!drain_events(&link, groups)) return 0;
    const volatile struct ena_event *q = dma_ptr(DMA_AENQ);
    return link.up && (q[slot(link.head, EVENT_DEPTH)].flags & 1) != phase(link.head, EVENT_DEPTH);
}

/* Called once with zero BSS, after PCI validation and paging_init. */
static void start_device(void) {
    if (!reset_device()) return;
    /* Reset has quiesced old queues. Keep the read-response page live. */
    for (uint64_t pa = DMA_AQ; pa < DMA_END; pa += PAGE_SIZE) kzero_page(pa);
    dma_barrier();
    wr(ENA_INTR_MASK, 1);
    wr_addr(ENA_AQ_BASE_LO, DMA_AQ);
    wr(ENA_AQ_CAPS, (64u << 16) | ADMIN_DEPTH);
    wr_addr(ENA_ACQ_BASE_LO, DMA_ACQ);
    wr(ENA_ACQ_CAPS, (64u << 16) | ADMIN_DEPTH);

    struct ena_admin_aq_entry cmd = { .opcode = ENA_GET_FEATURE };
    struct ena_admin_acq_entry reply;
    cmd.feature.feature_id = ENA_DEVICE_ATTRIBUTES;
    if (!attributes(&cmd, &reply) || reply.attr.max_mtu < MAX_FRAME_LEN - 14 ||
        reply.attr.phys_addr_width < 32 || reply.attr.phys_addr_width > 48 ||
        memcmp(reply.attr.mac, metal_nic.adopted_filter.nic_mac, 6)) return;
    if (!create_pair(ENA_SQ_TX, DMA_TXCQ, DMA_TXSQ) ||
        !create_pair(ENA_SQ_RX, DMA_RXCQ, DMA_RXSQ)) return;
    for (uint16_t i = 0; i < RX_SLOTS; i++) post_rx(i);
    dma_barrier();
    wr(RX_SQ_DB, metal_nic.rx_tail);
    metal_nic.boot_result = LINK_FAILED;
    if (finish_link(metal_nic.enabled_groups)) metal_nic.online = 1;
}

static void destroy_tx(void);

/* Retire the TX pair only on a runtime fault. A boot failure instead
 * leaves reset asserted. */
__attribute__((noinline))
static void stop_device(int tx_fault) {
    metal_nic.online = 0;
    if (tx_fault) {
        /* Only the validated metal setup owns these queue IDs and has
         * both unused admin slots available. */
        if (metal_nic.aq_tail != 11) return;
        /* No further admin commands after teardown. Bound each destroy
         * wait to the same 10 ms as the data completion. */
        destroy_tx();
        return;
    }
    wr(ENA_DEV_CTL, ENA_CTL_RESET);
    wr_addr(ENA_MMIO_RESP_LO, DMA_MMIO);
    if (!wait_status(ENA_STS_RESET_IN_PROGRESS, ENA_STS_RESET_IN_PROGRESS, 2000000000ULL))
        wr(ENA_DEV_CTL, ENA_CTL_RESET);
}

void nic_init(void) {
    if (metal_nic.boot_result != COLD) return;
    metal_nic.boot_result = STARTING;
    start_device();
    if (metal_nic.online) metal_nic.boot_result = ACTIVE;
    else {
        if (metal_nic.boot_result != LINK_FAILED)
            metal_nic.boot_result = metal_nic.aq_tail ? ADMIN_FAILED : RESET_FAILED;
        stop_device(0);
    }
    metal_boot_report();
}

/* A synchronous send either retires or permanently offlines the NIC. */
int nic_tx_space(void) { return metal_nic.online != 0; }

/* queue_submit verified TX SQ 0 and CQ 0. DESTROY_SQ encodes the
 * direction in bits 7:5 of byte 6, after the 16-bit SQ index. A missing
 * or failed SQ acknowledgement leaves the CQ potentially referenced.
 * Never reuse either queue or the charged buffer, even on success. */
__attribute__((noinline))
static void destroy_tx(void) {
    struct ena_admin_aq_entry cmd = { .opcode = ENA_DESTROY_SQ };
    struct ena_admin_acq_entry reply;
    cmd.raw[0] = (uint32_t)(ENA_SQ_TX << 5) << 16;
    if (!admin_submit(&cmd, &reply, TX_POLL_NS, TX_POLL_LIMIT)) return;
    cmd = (struct ena_admin_aq_entry){ .opcode = ENA_DESTROY_CQ };
    (void)admin_submit(&cmd, &reply, TX_POLL_NS, TX_POLL_LIMIT);
}

/* On metal only a matching completion permits a successful return.
 * 10 ms at 2.9 GHz. Also bound the number of reads if the clock stalls. */
__attribute__((noinline))
static int64_t complete_tx(uint64_t len) {
    const volatile struct ena_eth_io_tx_cdesc *cq = dma_ptr(DMA_TXCQ);
    const volatile struct ena_eth_io_tx_cdesc *c = &cq[slot(metal_nic.tx_head, IO_DEPTH)];
    uint64_t start = clock_now_ns();
    for (unsigned i = 0; i < TX_POLL_LIMIT; ++i) {
        if ((c->flags & 1u) == phase(metal_nic.tx_head, IO_DEPTH)) {
            dma_barrier();
            if (c->req_id != 0 || c->status || c->sub_qid) break;
            metal_nic.tx_head++;
            return (int64_t)len;
        }
        if (clock_now_ns() - start >= TX_POLL_NS) break;
    }
    stop_device(1);
    return -EIO;
}

int64_t sys_net_tx(struct proc *p, uint64_t ubuf, uint64_t len) {
    if (!p->can_net) return -EPERM;
    if (!metal_nic.online) return -EIO;
    if (len < MIN_FRAME_LEN || len > MAX_FRAME_LEN) return -EINVAL;
    uint8_t *frame = dma_ptr(DMA_TXBUF);
    if (copy_from_user(p, frame, ubuf, len)) return -EFAULT;
    if (!eth_filter_check(&metal_nic.adopted_filter, frame, len)) return -EACCES;
    if (!tx_budget_charge(len)) return -ENOSPC;
    /* The descriptor references the exact snapshot that passed the filter.
     * Its buffer remains owned by this request until its TX completion. */
    volatile struct ena_eth_io_tx_desc *sq = dma_ptr(DMA_TXSQ);
    volatile struct ena_eth_io_tx_desc *desc = &sq[slot(metal_nic.tx_tail, IO_DEPTH)];
    desc->meta_ctrl = 0; /* request ID zero */
    desc->buff_addr_lo = (uint32_t)DMA_TXBUF;
    desc->buff_addr_hi_hdr_sz = 0;
    dma_barrier();
    desc->len_ctrl = (uint32_t)len | (phase(metal_nic.tx_tail, IO_DEPTH) << 24) |
                     ENA_DESC_FIRST | ENA_DESC_LAST | ENA_TX_COMP_REQ;
    dma_barrier();
    wr(TX_SQ_DB, ++metal_nic.tx_tail);
    return complete_tx(len);
}

static volatile struct ena_eth_io_rx_cdesc_base *rx_completion(void) {
    volatile struct ena_eth_io_rx_cdesc_base *cq = dma_ptr(DMA_RXCQ);
    return &cq[slot(metal_nic.rx_head, IO_DEPTH)];
}

int nic_rx_ready(void) {
    return metal_nic.online && ((rx_completion()->status >> 24) & 1u) == phase(metal_nic.rx_head, IO_DEPTH);
}

int64_t sys_net_rx(struct proc *p, uint64_t ubuf, uint64_t len) {
    if (!p->can_net) return -EPERM;
    if (!metal_nic.online) return -EIO;
    if (!nic_rx_ready()) return -EAGAIN;
    dma_barrier();
    volatile struct ena_eth_io_rx_cdesc_base *c = rx_completion();
    uint16_t id = c->req_id, n = c->length;
    uint8_t off = c->offset;
    uint32_t ends = ENA_DESC_FIRST | ENA_DESC_LAST;
    if (id >= RX_SLOTS || n == 0 || (uint32_t)off + n > BUF_SIZE) {
        metal_nic.online = 0;
        return -EIO;
    }
    /* Every safe descriptor goes through the same length-dependent
     * filter, including fragments. Combine both bits before branching so
     * equal-length rejects reach the repost doorbell on the same step. */
    uint64_t complete = (c->status & ends) == ends;
    const uint8_t *frame = dma_ptr(DMA_RXBUF + (uint64_t)id * BUF_SIZE + off);
    uint64_t ok = eth_ingress_check(&metal_nic.adopted_filter, frame, n);
    int64_t result = -EAGAIN;
    uint64_t accept = complete & ok;
    /* Force the combined value into a register. Clang otherwise splits
     * this bitwise expression into two separate conditional branches. */
    __asm__ volatile("" : "+r"(accept));
    if (accept) {
        if (n > len) n = (uint16_t)len;
        result = copy_to_user(p, ubuf, frame, n) ? -EFAULT : (int64_t)n;
    }
    /* Retire and replenish even when the destination was inaccessible. */
    metal_nic.rx_head++;
    post_rx(id);
    dma_barrier();
    wr(RX_SQ_DB, metal_nic.rx_tail);
    return result;
}
