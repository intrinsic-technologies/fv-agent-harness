/* Fixed layout ABI and immutable c6i.metal filter template. */
#define FV_BOOT_CFG_OBJECT 1
#include "../src/kernel.h"

#define GIB 0x40000000ULL
#define MIB 0x100000ULL

#define SLOT_BASE(i)                                                                     \
    ((i) == 0 ? USER_SLOTS_PHYS_BASE                                                     \
     : (i) < COMPUTE_SLOT_END                                                            \
         ? USER_SLOTS_PHYS_BASE + SLOT0_PHYS_SIZE +                                      \
               ((uint64_t)(i) - 1u) * COMPUTE_SLOT_PHYS_SIZE                             \
         : USER_SLOTS_PHYS_BASE + SLOT0_PHYS_SIZE +                                      \
               (COMPUTE_SLOT_END - 1u) * COMPUTE_SLOT_PHYS_SIZE +                        \
               ((uint64_t)(i) - COMPUTE_SLOT_END) * CHILD_SLOT_PHYS_SIZE)
#define SLOT_SIZE(i)                                                                     \
    ((i) == 0 ? SLOT0_PHYS_SIZE                                                          \
     : (i) < COMPUTE_SLOT_END ? COMPUTE_SLOT_PHYS_SIZE : CHILD_SLOT_PHYS_SIZE)
#define SLOT_TABLES_BASE (PT_PHYS_BASE + K_KPT_LOW_OFF + CFG_LOW_MAP_GIB * 2 * MIB)
#define SLOT_PML4(i) (SLOT_TABLES_BASE + (uint64_t)(i) * K_SLOT_PT_STRIDE + K_SLOT_PML4_OFF)
#define SLOT_TABLES_END (SLOT_TABLES_BASE + BOOT_NSLOTS * K_SLOT_PT_STRIDE)

#define FOR_SLOTS(M) M(0), M(1), M(2), M(3), M(4), M(5), M(6), M(7), \
                     M(8), M(9), M(10), M(11), M(12), M(13), M(14), M(15)

#define LOW_END   (CFG_LOW_MAP_GIB * GIB)
#define HIGH_END  (CFG_HIGH_RAM_BASE + CFG_HIGH_RAM_GIB * GIB)
/* [b, b + s) is reachable through the kernel direct map (kva) with the configured tables. */
#define DIRECT_MAPPED(b, s)                                                              \
    (((b) + (s) <= LOW_END) ||                                                           \
     ((b) >= CFG_HIGH_RAM_BASE && (b) + (s) <= HIGH_END))
#define PAGE_ALIGNED(v) (((v) & (PAGE_SIZE - 1)) == 0)
#define DISJOINT(b0, s0, b1, s1) ((b0) + (s0) <= (b1) || (b1) + (s1) <= (b0))

__attribute__((section(".data.bootcfg.layout"), used, aligned(64)))
const struct boot_layout_cfg boot_layout = {
    .ramfs_phys_base = RAMFS_PHYS_BASE,
    .ramfs_phys_size = RAMFS_PHYS_SIZE,
    .pt_phys_base    = PT_PHYS_BASE,
    .pt_phys_size    = PT_PHYS_SIZE,
    .slot_base       = { FOR_SLOTS(SLOT_BASE) },
    .slot_size       = { FOR_SLOTS(SLOT_SIZE) },
    .slot_pml4       = { FOR_SLOTS(SLOT_PML4) },
    .low_map_gib     = CFG_LOW_MAP_GIB,
    .high_ram_base   = CFG_HIGH_RAM_BASE,
    .high_ram_gib    = CFG_HIGH_RAM_GIB,
    .nic_dma_base    = DMA_PHYS_BASE,
    .nic_dma_size    = DMA_PHYS_SIZE,
    .nic_mmio_base   = CFG_NIC_MMIO_BASE,
    .nic_pci_vendor_id = CFG_NIC_PCI_VENDOR,
    .nic_pci_device_id = CFG_NIC_PCI_DEVICE,
    .nic_is_mmio     = CFG_NIC_IS_MMIO,
};

__attribute__((section(".rodata.metal.filter"), used, aligned(8)))
const struct FilterCfg filter_cfg = {
#include "metal_net.h"
    .next_hop_mac = METAL_ROUTER_MAC,
    /* The immutable image template carries no guest identity. */
    .nic_mac = {0},
    .local_ip_be = METAL_GUEST_IP,
    .provider_ip_be = METAL_PROVIDER_IP,
    .provider_port_be = METAL_PROVIDER_PORT,
    ._pad = 0,
};

/* ---- Kernel direct map (boot_handoff.S) ---- */
_Static_assert(CFG_LOW_MAP_GIB >= 1 && CFG_LOW_MAP_GIB <= K_LOW_MAP_MAX_GIB, "low map GiB");
_Static_assert(LOW_END <= 0xC0000000ULL, "low identity map below the PCI hole");
_Static_assert((CFG_HIGH_RAM_BASE >= HIGH_DIRECT_PA && CFG_HIGH_RAM_BASE % GIB == 0 &&
                CFG_HIGH_RAM_BASE / GIB + CFG_HIGH_RAM_GIB <= K_HIGH_END_GIB), "high map");

/* ---- Page-table pool: kernel tables, 16 slot table sets, high-map PDs / PTs ---- */
_Static_assert(PAGE_ALIGNED(PT_PHYS_BASE) && PAGE_ALIGNED(PT_PHYS_SIZE), "pt pool aligned");
_Static_assert(DIRECT_MAPPED(PT_PHYS_BASE, PT_PHYS_SIZE) && PT_PHYS_BASE + PT_PHYS_SIZE <= LOW_END,
               "pt pool inside the low identity map (32-bit boot code builds it)");
_Static_assert(K_KPT_LOW_OFF + CFG_LOW_MAP_GIB * 2 * MIB + BOOT_NSLOTS * K_SLOT_PT_STRIDE <=
               K_KPD_HIGH_OFF, "slot tables");
_Static_assert(SLOT_TABLES_END <= PT_PHYS_BASE + PT_PHYS_SIZE, "slot tables in pool");
_Static_assert(K_KPT_HIGH_OFF + CFG_HIGH_RAM_GIB * 2 * MIB <= PT_PHYS_SIZE, "high PTs in pool");

/* ---- Ramfs pool ---- */
_Static_assert(RAMFS_PHYS_SIZE % (64 * PAGE_SIZE) == 0 && PAGE_ALIGNED(RAMFS_PHYS_BASE), "ramfs");
_Static_assert(RAMFS_PHYS_SIZE <= RAMFS_MAX_PHYS_SIZE, "ramfs bitmap capacity");
_Static_assert(RAMFS_PHYS_SIZE >= K_MAX_FILE_SIZE, "ramfs holds the staged /secret/api_token");
_Static_assert(RAMFS_PHYS_SIZE / PAGE_SIZE < 0xFFFFFFFFULL, "inode blk[] index range");
_Static_assert(DIRECT_MAPPED(RAMFS_PHYS_BASE, RAMFS_PHYS_SIZE), "ramfs direct mapped");

/* ---- NIC DMA window ---- */
_Static_assert(PAGE_ALIGNED(DMA_PHYS_BASE) && PAGE_ALIGNED(DMA_PHYS_SIZE), "dma aligned");
_Static_assert(DMA_PHYS_BASE + DMA_PHYS_SIZE <= LOW_END, "dma identity mapped");

_Static_assert(CFG_LOW_MAP_GIB == 1 && CFG_HIGH_RAM_GIB == 252, "c6i.metal RAM");
_Static_assert(LOW_END <= K_METAL_BAR0 && LOW_END <= K_METAL_UART, "MMIO above low map");

/* ---- Fixed regions pairwise disjoint ---- */
_Static_assert(KERNEL_PHYS_BASE + KERNEL_PHYS_SIZE <= BOOT_PHYS_BASE &&
               BOOT_PHYS_BASE + BOOT_PHYS_SIZE <= DMA_PHYS_BASE &&
               DMA_PHYS_BASE + DMA_PHYS_SIZE <= PT_PHYS_BASE, "low regions ordered");
_Static_assert(PT_PHYS_BASE + PT_PHYS_SIZE <= RAMFS_PHYS_BASE, "pt pool below ramfs");
_Static_assert(RAMFS_PHYS_BASE + RAMFS_PHYS_SIZE <= USER_SLOTS_PHYS_BASE, "ramfs below slots");

_Static_assert(RAMFS_PHYS_BASE == CFG_HIGH_RAM_BASE &&
               RAMFS_PHYS_BASE + RAMFS_PHYS_SIZE == USER_SLOTS_PHYS_BASE &&
               SLOT_BASE(BOOT_NSLOTS - 1) + CHILD_SLOT_PHYS_SIZE == HIGH_END,
               "ramfs and slots exactly partition the high map");
_Static_assert((USER_SLOTS_PHYS_BASE | SLOT0_PHYS_SIZE | COMPUTE_SLOT_PHYS_SIZE |
                CHILD_SLOT_PHYS_SIZE) % HUGE_PAGE_SIZE == 0, "huge page aligned slots");

/* ---- User slots: ordered, disjoint, direct mapped, large enough for the user window ---- */
_Static_assert(PAGE_ALIGNED(USER_SLOTS_PHYS_BASE) && PAGE_ALIGNED(SLOT0_PHYS_SIZE) &&
               PAGE_ALIGNED(COMPUTE_SLOT_PHYS_SIZE) && PAGE_ALIGNED(CHILD_SLOT_PHYS_SIZE), "slots");
_Static_assert(USER_WINDOW_SIZE <= SLOT0_PHYS_SIZE &&
               USER_WINDOW_SIZE + USER_HUGE_MAX_SIZE <= COMPUTE_SLOT_PHYS_SIZE &&
               USER_WINDOW_SIZE <= CHILD_SLOT_PHYS_SIZE, "window fits every slot");
_Static_assert(DIRECT_MAPPED(USER_SLOTS_PHYS_BASE, SLOT_BASE(15) + CHILD_SLOT_PHYS_SIZE -
                                                       USER_SLOTS_PHYS_BASE), "slots mapped");
_Static_assert(DISJOINT(USER_SLOTS_PHYS_BASE, SLOT_BASE(15) + CHILD_SLOT_PHYS_SIZE -
                                                  USER_SLOTS_PHYS_BASE,
                        KERNEL_PHYS_BASE, PT_PHYS_BASE + PT_PHYS_SIZE - KERNEL_PHYS_BASE),
               "slots disjoint from low kernel regions");
