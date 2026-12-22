/*
 * kconst.h: constants shared by boot_handoff.S, trap.S, arch.S and the C kernel.
 * Plain integer macros only (no C suffixes) so the file is includable from .S.
 * src/kernel.h statically asserts these against include/layout.h.
 */
#ifndef FV_KCONST_H
#define FV_KCONST_H

/* ---- GDT selectors (every descriptor has the Accessed bit, bit 40, preset) ---- */
#define KERNEL_CS      0x08   /* 64-bit DPL0 code  (STAR[47:32])           */
#define KERNEL_SS      0x10   /* DPL0 data         (STAR[47:32] + 8)       */
#define SYSRET_BASE    0x18   /* STAR[63:48]; GDT[3] is a non-present DPL0 placeholder */
#define USER_SS        0x23   /* DPL3 data         (0x18 + 8) | 3          */
#define USER_CS        0x2B   /* DPL3 64-bit code  (0x18 + 16) | 3         */
#define TSS_SEL        0x30   /* 16-byte 64-bit TSS descriptor             */
#define GDT_BYTES      64     /* 8 x 8-byte slots (TSS uses 2)             */

#define STAR_VALUE_HI  0x00180008  /* STAR[63:32]: SYSRET base 0x18, SYSCALL CS 0x08 */

/* ---- Boot region (BOOT_PHYS_BASE, 4 MiB): GDT, IDT, TSS+IOPB, IST1, RSP0 ---- */
#define K_BOOT_BASE     0x01200000
#define K_GDT_PA        (K_BOOT_BASE + 0x0000)
#define K_IDT_PA        (K_BOOT_BASE + 0x1000)
#define K_IDT_ENTRIES   32
#define K_TSS_PA        (K_BOOT_BASE + 0x2000)
#define K_TSS_IOPB_OFF  0x68                    /* IOPB right after the 104-byte TSS */
#define K_IOPB_BYTES    8193                    /* 8 KiB all-ones + trailing 0xFF sentinel */
#define K_TSS_LIMIT     (K_TSS_IOPB_OFF + K_IOPB_BYTES - 1)   /* 0x2068 */
#define K_IST1_BOTTOM   (K_BOOT_BASE + 0x10000)
#define K_IST1_TOP      (K_BOOT_BASE + 0x20000) /* 64 KiB #DB stack (TSS.IST1) */
#define K_KSTACK_BOTTOM (K_BOOT_BASE + 0x20000)
#define K_KSTACK_TOP    (K_BOOT_BASE + 0x40000) /* 128 KiB kernel stack (TSS.RSP0) */

/* ---- Trap frame (struct trapframe in kernel.h), built at K_KSTACK_TOP - TF_SIZE ---- */
#define TF_R15     0
#define TF_R14     8
#define TF_R13     16
#define TF_R12     24
#define TF_R11     32
#define TF_R10     40
#define TF_R9      48
#define TF_R8      56
#define TF_RBP     64
#define TF_RDI     72
#define TF_RSI     80
#define TF_RDX     88
#define TF_RCX     96
#define TF_RBX     104
#define TF_RAX     112
#define TF_VEC     120
#define TF_ERR     128
#define TF_RIP     136
#define TF_CS      144
#define TF_RFLAGS  152
#define TF_RSP     160
#define TF_SS      168
#define TF_SIZE    176
#define K_TF_ADDR  (K_KSTACK_TOP - TF_SIZE)

#define SYSCALL_VECTOR 256

/* ---- RFLAGS / MSR / control-register bits ---- */
#define RFLAGS_TF        0x100
#define RFLAGS_IF        0x200
#define RFLAGS_DF        0x400
#define RFLAGS_IOPL      0x3000
#define RFLAGS_NT        0x4000
#define RFLAGS_AC        0x40000
#define RFLAGS_USER_CLEAR 0x7300   /* TF | IF | IOPL | NT */
#define RFLAGS_FIXED1    0x2
#define FMASK_VALUE      0x44700   /* SFMASK: TF | IF | DF | NT | AC */

#define MSR_EFER      0xC0000080
#define MSR_STAR      0xC0000081
#define MSR_LSTAR     0xC0000082
#define MSR_FMASK     0xC0000084
#define MSR_FS_BASE   0xC0000100
#define MSR_GS_BASE   0xC0000101
#define EFER_SCE      0x1
#define EFER_LME      0x100
#define EFER_NXE      0x800    /* set at boot for supervisor MMIO */

#define CR0_PE  0x1
#define CR0_MP  0x2
#define CR0_EM  0x4
#define CR0_TS  0x8
#define CR0_NE  0x20
#define CR0_WP  0x10000
#define CR0_AM  0x40000
#define CR0_PG  0x80000000
#define CR4_PAE        0x20
#define CR4_OSFXSR     0x200
#define CR4_OSXMMEXCPT 0x400

/* ---- Page-table entry bits ---- */
#define PTE_P   0x1
#define PTE_RW  0x2
#define PTE_US  0x4
#define PTE_PWT 0x8
#define PTE_PCD 0x10
#define PTE_A   0x20
#define PTE_D   0x40
#define PTE_PS  0x80
#define PTE_XD  0x8000000000000000  /* execute-disable (requires EFER.NXE) */
#define PTE_KNONLEAF 0x23   /* P | RW | A           (U/S = 0) */
#define PTE_KLEAF    0x63   /* P | RW | A | D       (U/S = 0) */
#define PTE_UNONLEAF 0x27   /* P | RW | US | A                */
#define PTE_ULEAF    0x67   /* P | RW | US | A | D            */
#define PTE_ULEAF_2M 0xE7   /* P | RW | US | A | D | PS (2 MiB user huge leaf) */
#define PTE_KMMIO    0x7B   /* P | RW | PWT | PCD | A | D (U/S = 0, PAT index 3 = UC); | PTE_XD */

/* ---- Static page-table pool: offsets from the runtime boot_layout.pt_phys_base ---- */
#define K_KPML4_OFF      0x0000                 /* kernel boot PML4 (CR3 outside user slots) */
#define K_KPDPT_LOW_OFF  0x1000
#define K_KPDPT_HIGH_OFF 0x2000                 /* used iff boot_layout.high_ram_gib != 0 */
#define K_KPT_MMIO_OFF   0x3000                 /* NIC MMIO window PT (paging_init) */
#define K_KPD_LOW_OFF    0x4000                 /* up to K_LOW_MAP_MAX_GIB PD pages */
#define K_KPT_LOW_OFF    0x10000                /* low_map_gib * 2 MiB of PTs, then slot sets */
#define K_LOW_MAP_MAX_GIB 4
#define K_PT_ZERO_BYTES  0x9000                 /* roots, low PDs, NIC and UART PTs */
#define K_SLOT_PT_STRIDE 0x48000                /* 288 KiB per slot: PML4, PDPT, PD_4K, 32 PTs, 32 huge PDs */
#define K_SLOT_PML4_OFF  0x0000
#define K_SLOT_PDPT_OFF  0x1000
#define K_SLOT_PD_OFF    0x2000
#define K_SLOT_PT_OFF    0x3000
#define K_SLOT_NPT       32                     /* 32 PTs x 2 MiB = 64 MiB 4 KiB user base window */
#define K_SLOT_HUGE_PD_OFF 0x23000              /* 32 huge PDs x 1 GiB = 32 GiB 2 MiB compute arena */
#define K_SLOT_HUGE_NPD  32
#define K_SLOT_HUGE_PDPT_IDX 8                  /* PDPT[8..39] = VA [8 GiB, 40 GiB) */

/* Fixed large ENA profile. The extra PT is in the pool, separate from boot IST2. */
#define K_METAL_BAR0     0xA8000000
#define K_METAL_BAR_SIZE 0x2000
#define K_METAL_UART     0xEA600000
#define K_KPT_UART_OFF   0x8000
#define K_METAL_NIC_BDF  0x3000

/* High direct map (boot_layout.high_ram_gib != 0): VA = PA + 0xFFFF_8000_0000_0000 for PA in
 * [high_ram_base, high_ram_base + high_ram_gib GiB), high_ram_base >= 4 GiB, 1 GiB aligned. */
#define K_HIGH_PML4_IDX  256
#define K_HIGH_DIRECT_PA 0x100000000            /* == layout.h HIGH_DIRECT_PA */
#define K_HIGH_OFF       0xFFFF800000000000     /* == layout.h HIGH_DIRECT_OFF */
#define K_HIGH_END_GIB   256                    /* first GiB + high_ram_gib <= 256 */
#define K_KPD_HIGH_OFF   0x700000               /* PD page for GiB j at +j*4K (j < 256) */
#define K_KPT_HIGH_OFF   0x800000               /* PTs for the high_ram_gib GiB, 2 MiB each */

#define K_MAX_FILE_SIZE 0x800000                /* 2048 * 4096 = 8 MiB */

/* ---- struct boot_layout_cfg (include/layout.h) field offsets, checked in kernel.h ---- */
#define BLC_RAMFS_PHYS_BASE 0
#define BLC_RAMFS_PHYS_SIZE 8
#define BLC_PT_PHYS_BASE    16
#define BLC_PT_PHYS_SIZE    24
#define BLC_SLOT_BASE       32
#define BLC_SLOT_SIZE       160
#define BLC_SLOT_PML4       288
#define BLC_LOW_MAP_GIB     416
#define BLC_HIGH_RAM_BASE   424
#define BLC_HIGH_RAM_GIB    432
#define BLC_NIC_DMA_BASE    440
#define BLC_NIC_DMA_SIZE    448
#define BLC_NIC_MMIO_BASE   456
#define BLC_NIC_PCI_VENDOR  464                 /* uint16_t */
#define BLC_NIC_PCI_DEVICE  466                 /* uint16_t */
#define BLC_NIC_IS_MMIO     468                 /* uint32_t */
#define BLC_SIZE            472

/* ---- Multiboot1 ---- */
#define MB_HEADER_MAGIC   0x1BADB002
#define MB_HEADER_FLAGS   0x00010003   /* page-align modules | mem info | address fields */
#define MB_BOOT_MAGIC     0x2BADB002

/* ---- PCI configuration mechanism #1 (metal_pci_init) ---- */
#define PCI_CFG_ADDR        0xCF8
#define PCI_CFG_DATA        0xCFC
#define PCI_CFG_ENABLE      0x80000000
#define PCI_CMD_IO          0x0001
#define PCI_CMD_MEM         0x0002
#define PCI_CMD_MASTER      0x0004

#endif /* FV_KCONST_H */
