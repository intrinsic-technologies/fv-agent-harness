#ifndef FV_KERNEL_LAYOUT_H
#define FV_KERNEL_LAYOUT_H

#include <stdint.h>

/* c6i.metal, 1 GiB low identity map and 252 GiB high direct map.
 * Keep the physical layout block at the runtime core's fixed ABI. */
#define KERNEL_PHYS_BASE  0x0000000000200000ULL  /* 2 MiB */
#define KERNEL_PHYS_SIZE  0x0000000001000000ULL  /* 16 MiB */

#define BOOT_PHYS_BASE    0x0000000001200000ULL  /* 18 MiB */
#define BOOT_PHYS_SIZE    0x0000000000400000ULL  /* 4 MiB (GDT, IDT, TSS, RSP0, IST1) */

#define DMA_PHYS_BASE     0x0000000001600000ULL  /* 22 MiB */
#define DMA_PHYS_SIZE     0x0000000000400000ULL  /* 4 MiB (NIC TX/RX rings & buffers) */

#define PT_PHYS_BASE      0x0000000001A00000ULL  /* 26 MiB */

/* Kernel direct map: PA < HIGH_DIRECT_PA is identity mapped; PA >= HIGH_DIRECT_PA (only when
 * boot_layout.high_ram_gib != 0) is mapped at VA = PA + HIGH_DIRECT_OFF (PML4[256]). */
#define HIGH_DIRECT_PA    0x0000000100000000ULL  /* 4 GiB (above the PCI MMIO hole) */
#define HIGH_DIRECT_OFF   0xFFFF800000000000ULL

/* Static capacity bounds every runtime layout must respect (fixed .bss table sizes). */
#define RAMFS_MAX_PHYS_SIZE 0x0000001000000000ULL /* 64 GiB: sizes the ramfs block bitmap */
#define BOOT_NSLOTS       16

#define METAL_BOOT_PARAMS 0x801000
struct metal_boot_params {
    uint8_t seed[32];
    uint64_t epoch_sec;
};
_Static_assert(sizeof(struct metal_boot_params) == 40, "binary boot parameters");

struct boot_layout_cfg {
    uint64_t ramfs_phys_base;            /* ramfs data pool [base, base + size) */
    uint64_t ramfs_phys_size;
    uint64_t pt_phys_base;               /* static page-table pool (kernel PML4 at +0) */
    uint64_t pt_phys_size;
    uint64_t slot_base[BOOT_NSLOTS];     /* user slot i physical slice */
    uint64_t slot_size[BOOT_NSLOTS];
    uint64_t slot_pml4[BOOT_NSLOTS];     /* PA of slot i's PML4 inside the PT pool */
    uint64_t low_map_gib;                /* identity map [0, low_map_gib GiB), 4 KiB leaves */
    uint64_t high_ram_base;              /* direct map [high_ram_base, + high_ram_gib GiB) */
    uint64_t high_ram_gib;               /* 0 = no high direct map */
    uint64_t nic_dma_base;               /* NIC DMA rings & buffers */
    uint64_t nic_dma_size;
    uint64_t nic_mmio_base;              /* retained layout word, never used for BAR0 */
    uint16_t nic_pci_vendor_id;
    uint16_t nic_pci_device_id;
    uint32_t nic_is_mmio;
};

#ifdef FV_BOOT_CFG_OBJECT
/* 256 GiB c6i.metal profile: PT pool below 3 GiB; user slices & ramfs above 4 GiB.
 * 43 GiB ramfs + 4 GiB service + 5 x 33 GiB compute slots (tools, core, children 3..5;
 * each holds 64 MiB 4 KiB base + full 32 GiB 2 MiB compute arena) + 10 x 4 GiB child slots
 * = 252 GiB exact ([4 GiB, 256 GiB)). */
#define CFG_LOW_MAP_GIB       1ULL                   /* identity map [0, 1 GiB) */
#define CFG_HIGH_RAM_BASE     0x0000000100000000ULL  /* 4 GiB (above PCI MMIO hole) */
#define CFG_HIGH_RAM_GIB      252ULL                 /* direct map [4 GiB, 256 GiB) */
#define PT_PHYS_SIZE          0x0000000020000000ULL  /* 512 MiB (maps up to 256 GiB of 4 KiB pages) */
#define RAMFS_PHYS_BASE       0x0000000100000000ULL  /* 4 GiB */
#define RAMFS_PHYS_SIZE       0x0000000AC0000000ULL  /* 43 GiB ramfs data pool */
#define USER_SLOTS_PHYS_BASE  0x0000000BC0000000ULL  /* 47 GiB */
#define SLOT0_PHYS_SIZE       0x0000000100000000ULL  /* 4 GiB (service, slot 0) */
#define COMPUTE_SLOT_PHYS_SIZE 0x0000000840000000ULL /* 33 GiB (tools, core, children 3..5) */
#define COMPUTE_SLOT_END      6u                     /* slots 1..5 get 33 GiB each */
#define CHILD_SLOT_PHYS_SIZE  0x0000000100000000ULL  /* 4 GiB x 10 (children 6..15) */
#define CFG_NIC_PCI_VENDOR    0x1D0Fu
#define CFG_NIC_PCI_DEVICE    0xEC20u
#define CFG_NIC_IS_MMIO       1u
/* Byte-for-byte layout compatibility. PCI validates and programs K_METAL_BAR0. */
#define CFG_NIC_MMIO_BASE     0xFE000000ULL
#endif /* FV_BOOT_CFG_OBJECT */

#endif /* FV_KERNEL_LAYOUT_H */
