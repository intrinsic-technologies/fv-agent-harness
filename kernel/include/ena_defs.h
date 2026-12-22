/* SPDX-License-Identifier: GPL-2.0 OR Linux-OpenIB */
/* ENA wire formats, derived from the Linux AWS ENA ena_*_defs.h headers.
 * Copyright 2015-2020 Amazon.com, Inc. or its affiliates. All rights reserved.
 * All multibyte fields are little-endian (native on x86). */
#ifndef FV_ENA_DEFS_H
#define FV_ENA_DEFS_H

#include <stdint.h>
#include <stddef.h>

enum {
    ENA_BAR_SIZE = 0x2000,
    ENA_CAPS = 0x08,
    ENA_AQ_BASE_LO = 0x10, ENA_AQ_BASE_HI = 0x14, ENA_AQ_CAPS = 0x18,
    ENA_ACQ_BASE_LO = 0x20, ENA_ACQ_BASE_HI = 0x24, ENA_ACQ_CAPS = 0x28,
    ENA_AQ_DB = 0x2c, ENA_INTR_MASK = 0x4c, ENA_DEV_CTL = 0x54,
    ENA_DEV_STS = 0x58, ENA_MMIO_REG_READ = 0x5c,
    ENA_MMIO_RESP_LO = 0x60, ENA_MMIO_RESP_HI = 0x64,
    ENA_CTL_RESET = 1, ENA_STS_READY = 1, ENA_STS_RESET_IN_PROGRESS = 8,
    ENA_AENQ_CAPS = 0x34, ENA_AENQ_BASE_LO = 0x38, ENA_AENQ_BASE_HI = 0x3c,
    ENA_AENQ_HEAD_DB = 0x40,
    ENA_SET_FEATURE = 9, ENA_CTRL_DATA_INDIRECT = 4,
    ENA_RSS_TABLE = 12, ENA_MTU = 14, ENA_AENQ_CONFIG = 26, ENA_HOST_ATTR = 28,
    ENA_CREATE_SQ = 1, ENA_DESTROY_SQ = 2, ENA_CREATE_CQ = 3, ENA_DESTROY_CQ = 4,
    ENA_GET_FEATURE = 8,
    ENA_DEVICE_ATTRIBUTES = 1, ENA_SQ_TX = 1, ENA_SQ_RX = 2,
    ENA_PLACEMENT_HOST = 1, ENA_SQ_CONTIGUOUS = 1,
    ENA_DESC_PHASE = 1u << 24, ENA_DESC_FIRST = 1u << 26,
    ENA_DESC_LAST = 1u << 27, ENA_TX_COMP_REQ = 1u << 28,
    ENA_RX_FIRST = 4, ENA_RX_LAST = 8, ENA_RX_COMP_REQ = 16, ENA_RX_MBO = 32
};

struct ena_common_mem_addr {
    uint32_t low;
    uint16_t high, reserved;
};

struct ena_admin_aq_entry {
    uint16_t command_id;
    uint8_t opcode, flags;
    union {
        uint32_t raw[15];
        struct {
            uint32_t control_buffer[3];
            uint8_t select, feature_id, version, reserved;
        } feature;
        struct {
            uint8_t caps1, entry_words;
            uint16_t depth;
            uint32_t msix_vector;
            struct ena_common_mem_addr base;
        } cq;
        struct {
            uint8_t identity, reserved, placement_completion, contiguous;
            uint16_t cq_idx, depth;
            struct ena_common_mem_addr base;
        } sq;
    };
};

struct ena_admin_acq_entry {
    uint16_t command_id;
    uint8_t status, flags;
    uint16_t extended_status, sq_head;
    union {
        uint32_t raw[14];
        struct {
            uint32_t impl_id, device_version, supported_features, capabilities;
            uint32_t phys_addr_width, virt_addr_width;
            uint8_t mac[6], reserved[2];
            uint32_t max_mtu;
        } attr;
        struct {
            uint16_t idx, actual_depth;
            uint32_t numa_offset, head_db, interrupt_unmask;
        } cq;
        struct {
            uint16_t idx, reserved;
            uint32_t doorbell, llq_desc, llq_header;
        } sq;
    };
};

struct ena_host_info {
    uint32_t os_type;
    char distribution[128];
    uint32_t dist_version;
    char kernel[32];
    uint32_t kernel_version, driver_version, network_features[2];
    uint16_t spec_version, bdf, cpus, reserved;
    uint32_t features;
};

struct ena_event {
    uint16_t group, syndrome;
    uint8_t flags, reserved[11];
    uint32_t data[12];
};

_Static_assert(sizeof(struct ena_host_info) == 196 && offsetof(struct ena_host_info, bdf) == 186,
               "host attributes");
_Static_assert(sizeof(struct ena_event) == 64 && offsetof(struct ena_event, data) == 16, "AENQ");

struct ena_mmio_read_resp {
    uint16_t req_id, reg_off;
    uint32_t reg_val;
};

struct ena_eth_io_tx_desc {
    uint32_t len_ctrl, meta_ctrl, buff_addr_lo, buff_addr_hi_hdr_sz;
};

struct ena_eth_io_tx_cdesc {
    uint16_t req_id;
    uint8_t status, flags;
    uint16_t sub_qid, sq_head_idx;
};

struct ena_eth_io_rx_desc {
    uint16_t length;
    uint8_t reserved2, ctrl;
    uint16_t req_id, reserved6;
    uint32_t buff_addr_lo;
    uint16_t buff_addr_hi, reserved16_w3;
};

struct ena_eth_io_rx_cdesc_base {
    uint32_t status;
    uint16_t length, req_id;
    uint32_t hash;
    uint16_t sub_qid;
    uint8_t offset, reserved;
};

_Static_assert(sizeof(struct ena_admin_aq_entry) == 64, "AQ entry");
_Static_assert(sizeof(struct ena_admin_acq_entry) == 64, "ACQ entry");
_Static_assert(sizeof(struct ena_eth_io_tx_desc) == 16, "TX descriptor");
_Static_assert(sizeof(struct ena_eth_io_rx_desc) == 16, "RX descriptor");
_Static_assert(sizeof(struct ena_eth_io_tx_cdesc) == 8, "TX completion");
_Static_assert(sizeof(struct ena_eth_io_rx_cdesc_base) == 16, "RX completion");
_Static_assert(sizeof(struct ena_mmio_read_resp) == 8, "readless MMIO response");
_Static_assert(offsetof(struct ena_admin_aq_entry, flags) == 3 &&
               offsetof(struct ena_admin_aq_entry, feature.control_buffer) == 4 &&
               offsetof(struct ena_admin_aq_entry, raw[4]) == 20, "AQ header");
_Static_assert(offsetof(struct ena_admin_acq_entry, status) == 2 &&
               offsetof(struct ena_admin_acq_entry, flags) == 3 &&
               offsetof(struct ena_admin_acq_entry, extended_status) == 4 &&
               offsetof(struct ena_admin_acq_entry, sq_head) == 6, "ACQ header");
_Static_assert(offsetof(struct ena_admin_acq_entry, cq.idx) == 8 &&
               offsetof(struct ena_admin_acq_entry, cq.actual_depth) == 10 &&
               offsetof(struct ena_admin_acq_entry, cq.head_db) == 16 &&
               offsetof(struct ena_admin_acq_entry, cq.interrupt_unmask) == 20, "CQ reply");
_Static_assert(offsetof(struct ena_eth_io_tx_cdesc, flags) == 3 &&
               offsetof(struct ena_eth_io_tx_cdesc, sub_qid) == 4 &&
               offsetof(struct ena_eth_io_tx_cdesc, sq_head_idx) == 6, "TX completion ownership");
_Static_assert(offsetof(struct ena_admin_aq_entry, feature.feature_id) == 17, "feature id");
_Static_assert(offsetof(struct ena_admin_aq_entry, cq.base) == 12, "CQ base");
_Static_assert(offsetof(struct ena_admin_aq_entry, sq.base) == 12, "SQ base");
_Static_assert(offsetof(struct ena_admin_acq_entry, attr.mac) == 32, "device MAC");
_Static_assert(offsetof(struct ena_admin_acq_entry, attr.max_mtu) == 40, "max MTU");
_Static_assert(offsetof(struct ena_admin_acq_entry, sq.doorbell) == 12, "SQ doorbell");
#endif
