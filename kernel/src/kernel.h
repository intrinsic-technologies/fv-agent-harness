/*
 * kernel.h: internal interfaces of the freestanding fv-agent-harness kernel.
 *
 * Discipline: pure GPR integer C, no heap, no function
 * pointers, no jump tables, fixed static tables, every loop statically bounded.
 */
#ifndef FV_KERNEL_H
#define FV_KERNEL_H

#include <stdint.h>
#include <stddef.h>
#include "../include/abi.h"
#include "../include/layout.h"
#include "../arch/kconst.h"

/* ---- Cross-checks between kconst.h (asm-visible) and layout.h ---- */
_Static_assert(K_BOOT_BASE == BOOT_PHYS_BASE, "boot region");
_Static_assert(K_KSTACK_TOP <= BOOT_PHYS_BASE + BOOT_PHYS_SIZE, "boot region size");
_Static_assert(K_SLOT_PT_OFF + K_SLOT_NPT * 0x1000 == K_SLOT_HUGE_PD_OFF &&
               K_SLOT_HUGE_PD_OFF + K_SLOT_HUGE_NPD * 0x1000 <= K_SLOT_PT_STRIDE,
               "slot PT stride");
_Static_assert(K_HIGH_DIRECT_PA == HIGH_DIRECT_PA && K_HIGH_OFF == HIGH_DIRECT_OFF, "direct map");
_Static_assert(K_KPD_LOW_OFF + K_LOW_MAP_MAX_GIB * 0x1000 <= K_PT_ZERO_BYTES, "low PDs zeroed");
_Static_assert(K_KPD_HIGH_OFF + K_HIGH_END_GIB * 0x1000 <= K_KPT_HIGH_OFF, "high PDs");
/* NIC MMIO window tables: boot-zeroed, disjoint from PML4 / PDPTs / the low-map PDs in use. */
_Static_assert(K_KPDPT_HIGH_OFF + 0x1000 <= K_KPT_MMIO_OFF && K_KPT_MMIO_OFF + 0x1000 <= K_KPD_LOW_OFF,
               "MMIO PT page");

/* ABI retained for the pinned runtime core. */
extern const struct boot_layout_cfg boot_layout;
_Static_assert(offsetof(struct boot_layout_cfg, ramfs_phys_base) == BLC_RAMFS_PHYS_BASE, "BLC");
_Static_assert(offsetof(struct boot_layout_cfg, ramfs_phys_size) == BLC_RAMFS_PHYS_SIZE, "BLC");
_Static_assert(offsetof(struct boot_layout_cfg, pt_phys_base) == BLC_PT_PHYS_BASE, "BLC");
_Static_assert(offsetof(struct boot_layout_cfg, pt_phys_size) == BLC_PT_PHYS_SIZE, "BLC");
_Static_assert(offsetof(struct boot_layout_cfg, slot_base) == BLC_SLOT_BASE, "BLC");
_Static_assert(offsetof(struct boot_layout_cfg, slot_size) == BLC_SLOT_SIZE, "BLC");
_Static_assert(offsetof(struct boot_layout_cfg, slot_pml4) == BLC_SLOT_PML4, "BLC");
_Static_assert(offsetof(struct boot_layout_cfg, low_map_gib) == BLC_LOW_MAP_GIB, "BLC");
_Static_assert(offsetof(struct boot_layout_cfg, high_ram_base) == BLC_HIGH_RAM_BASE, "BLC");
_Static_assert(offsetof(struct boot_layout_cfg, high_ram_gib) == BLC_HIGH_RAM_GIB, "BLC");
_Static_assert(offsetof(struct boot_layout_cfg, nic_dma_base) == BLC_NIC_DMA_BASE, "BLC");
_Static_assert(offsetof(struct boot_layout_cfg, nic_dma_size) == BLC_NIC_DMA_SIZE, "BLC");
_Static_assert(offsetof(struct boot_layout_cfg, nic_mmio_base) == BLC_NIC_MMIO_BASE, "BLC");
_Static_assert(offsetof(struct boot_layout_cfg, nic_pci_vendor_id) == BLC_NIC_PCI_VENDOR, "BLC");
_Static_assert(offsetof(struct boot_layout_cfg, nic_pci_device_id) == BLC_NIC_PCI_DEVICE, "BLC");
_Static_assert(offsetof(struct boot_layout_cfg, nic_is_mmio) == BLC_NIC_IS_MMIO, "BLC");
_Static_assert(sizeof(struct boot_layout_cfg) == BLC_SIZE, "BLC size");
_Static_assert(BOOT_NSLOTS == MAX_PROCS, "one layout slot per proc");

static inline uint64_t slot_phys_base(uint32_t slot) {
    return boot_layout.slot_base[slot];
}

static inline uint64_t slot_phys_size(uint32_t slot) {
    return boot_layout.slot_size[slot];
}

/* PA of the kernel boot PML4 (CR3 while no user slot is active). */
static inline uint64_t kernel_pml4(void) {
    return boot_layout.pt_phys_base + K_KPML4_OFF;
}

#define PAGE_SIZE      4096ULL
#define PAGE_MASK      (~(PAGE_SIZE - 1))
#define PTE_ADDR_MASK  0x000FFFFFFFFFF000ULL

/* ---- User virtual windows: 64 MiB 4 KiB base + up to 32 GiB 2 MiB huge compute arena ---- */
#define USER_WINDOW_SIZE    0x0000000004000000ULL        /* 64 MiB = 32 PTs (4 KiB pages) */
#define USER_VA_END         (USER_VA_BASE + USER_WINDOW_SIZE)
#define USER_WINDOW_PAGES   (USER_WINDOW_SIZE / PAGE_SIZE) /* 16384 */
#define USER_MMAP_BASE      (USER_VA_BASE + 0x0000000002000000ULL) /* ELF + brk below, 4 KiB mmap above */
#define USER_STACK_SIZE     0x0000000000100000ULL        /* 1 MiB initial stack */
#define USER_STACK_BOTTOM   (USER_STACK_TOP - USER_STACK_SIZE)
#define USER_CANON_LIMIT    0x0000800000000000ULL
#define HUGE_PAGE_SIZE      0x0000000000200000ULL        /* 2 MiB huge page */
#define HUGE_PAGE_MASK      (~(HUGE_PAGE_SIZE - 1))
#define HUGE_SUBPAGES       (HUGE_PAGE_SIZE / PAGE_SIZE) /* 512 x 4 KiB */
#define USER_HUGE_BASE      0x0000000200000000ULL        /* 8 GiB (PDPT[8..39]) */
#define USER_HUGE_MAX_SIZE  0x0000000800000000ULL        /* 32 GiB = 32 PDs x 512 x 2 MiB */
#define USER_HUGE_END       (USER_HUGE_BASE + USER_HUGE_MAX_SIZE)
#define USER_HUGE_MAX_PAGES (USER_HUGE_MAX_SIZE / HUGE_PAGE_SIZE) /* 16384 */
_Static_assert(USER_STACK_TOP < USER_VA_END, "stack in window");
_Static_assert(USER_WINDOW_PAGES == K_SLOT_NPT * 512, "window == slot PTs");
_Static_assert(USER_HUGE_MAX_PAGES == K_SLOT_HUGE_NPD * 512, "huge arena == slot huge PDs");
_Static_assert((USER_HUGE_BASE >> 30) == K_SLOT_HUGE_PDPT_IDX &&
               (USER_HUGE_END >> 30) == K_SLOT_HUGE_PDPT_IDX + K_SLOT_HUGE_NPD,
               "huge PDPT indices");
_Static_assert((USER_WINDOW_SIZE & (HUGE_PAGE_SIZE - 1)) == 0, "huge PA offset 2 MiB aligned");

/* ---- Trap frame (== kconst.h TF_*) ---- */
struct trapframe {
    uint64_t r15, r14, r13, r12, r11, r10, r9, r8;
    uint64_t rbp, rdi, rsi, rdx, rcx, rbx, rax;
    uint64_t vector, errcode;
    uint64_t rip, cs, rflags, rsp, ss;
};
_Static_assert(sizeof(struct trapframe) == TF_SIZE, "trapframe size");
#define CHECK_TF(field, offset) \
    _Static_assert(offsetof(struct trapframe, field) == (offset), #offset)
CHECK_TF(r15, TF_R15);
CHECK_TF(r14, TF_R14);
CHECK_TF(r13, TF_R13);
CHECK_TF(r12, TF_R12);
CHECK_TF(r11, TF_R11);
CHECK_TF(r10, TF_R10);
CHECK_TF(r9, TF_R9);
CHECK_TF(r8, TF_R8);
CHECK_TF(rbp, TF_RBP);
CHECK_TF(rdi, TF_RDI);
CHECK_TF(rsi, TF_RSI);
CHECK_TF(rdx, TF_RDX);
CHECK_TF(rcx, TF_RCX);
CHECK_TF(rbx, TF_RBX);
CHECK_TF(rax, TF_RAX);
CHECK_TF(vector, TF_VEC);
CHECK_TF(errcode, TF_ERR);
CHECK_TF(rip, TF_RIP);
CHECK_TF(cs, TF_CS);
CHECK_TF(rflags, TF_RFLAGS);
CHECK_TF(rsp, TF_RSP);
CHECK_TF(ss, TF_SS);
#undef CHECK_TF

#define TF_QWORDS (TF_SIZE / 8)
_Static_assert(TF_SIZE % 8 == 0, "whole words in a trapframe");
_Static_assert(TF_QWORDS == 22, "trapframe save and restore loop bounds");

/* ---- Wait marker for blocking calls. Also a valid, completed lseek offset. ---- */
#define K_BLOCK  ((int64_t)0x4000000000000000LL)
#define K_NONE   0xFFFFFFFFu

/* ---- Processes ---- */
enum { P_FREE = 0, P_RUNNABLE = 1, P_BLOCKED = 2, P_ZOMBIE = 3 };

#define FDF_CLOEXEC        0x1   /* user-visible FD_CLOEXEC */
#define FDF_KERNEL_CLOEXEC 0x2   /* immutable, propagated by dup2 / F_DUPFD */

struct fdent {
    uint16_t of;      /* ofile index + 1, 0 = closed */
    uint8_t  flags;
    uint8_t  pad;
};

struct proc {
    uint8_t  fx[512] __attribute__((aligned(16)));   /* FXSAVE64 image */
    struct trapframe tf;                              /* saved user context */
    uint32_t state;
    uint32_t pid;
    uint32_t ppid;
    uint32_t uid;
    uint32_t can_net;
    uint32_t can_fs;
    uint32_t can_fork;
    uint32_t resume_iret;     /* next resume via IRETQ (fresh image: all GPRs exact) */
    int32_t  exit_status;
    uint32_t cwd;             /* inode index */
    uint64_t cr3;             /* PA of this slot's PML4 */
    uint64_t fs_base;
    uint64_t brk_start;
    uint64_t brk_cur;
    uint64_t mapped_pages;
    uint64_t poll_deadline;
    struct fdent fds[MAX_FDS];
};

/* The proof tracks transfer of the entire saved frame, including the
 * syscall number in RAX. The process state is outside this write range.
 * The static assertions below fix where the frame lies in the process record. */
_Static_assert(offsetof(struct proc, tf) == sizeof(((struct proc *)0)->fx), "frame follows FXSAVE");
_Static_assert(offsetof(struct proc, tf) + TF_SIZE == offsetof(struct proc, state), "frame boundary");
_Static_assert(_Alignof(struct proc) >= 16, "aligned FXSAVE slots");
_Static_assert(MAX_PROCS == 16, "scheduler search bound");

extern struct proc procs[MAX_PROCS];
extern uint32_t cur_slot;     /* running slot or K_NONE */

/* ---- Open file descriptions ---- */
#define MAX_OFILES 128
enum { OF_FREE = 0, OF_FILE = 1, OF_DIR = 2, OF_PIPE_R = 3, OF_PIPE_W = 4 };
struct ofile {
    uint32_t refs;
    uint32_t kind;
    uint32_t obj;       /* inode index or pipe index */
    uint32_t oflags;    /* O_ACCMODE | O_APPEND */
    uint64_t off;       /* byte offset (files) or last d_ino (directories) */
};
extern struct ofile ofiles[MAX_OFILES];

/* ---- Pipes ---- */
struct pipe {
    uint32_t used;
    uint32_t readers;
    uint32_t writers;
    uint32_t head;
    uint32_t count;
    uint32_t pad;
    uint8_t  buf[PIPE_BUF_SIZE];
};
extern struct pipe pipes[MAX_PIPES];

/* ---- Ramfs ---- */
#define RAMFS_MAX_BLOCKS  (RAMFS_MAX_PHYS_SIZE / PAGE_SIZE)  /* runtime: ramfs_phys_size / 4 KiB */
#define MAX_FILE_BLOCKS   2048                   /* 8 MiB per file */
#define MAX_FILE_SIZE     ((uint64_t)MAX_FILE_BLOCKS * PAGE_SIZE)
#define NAME_MAX_LEN      60
#define INO_ROOT          0u
#define INO_API_TOKEN     2u  /* third allocated inode, id 3 */
#define UID_ROOT          0u
#define UID_AGENT         1u
#define UID_TOOLS         2u
#define S_IFIFO           0010000u
#define PERM_R            4u
#define PERM_W            2u
#define PERM_X            1u

struct inode {
    uint64_t id;          /* monotonic inode id, 0 = free slot */
    uint64_t size;
    uint32_t mode;
    uint32_t uid;
    uint32_t parent;
    uint32_t nlink;       /* 1 while linked in the tree */
    uint32_t open_refs;   /* ofiles referencing it */
    uint32_t pad;
    char     name[64];
    uint32_t blk[MAX_FILE_BLOCKS];   /* block index + 1, 0 = hole (reads as zero) */
};
extern struct inode inodes[MAX_INODES];
extern uint64_t next_inode_id;

/* ---- Physical memory access (kernel direct map) ----
 * Identical code for every layout: PA < 4 GiB is identity mapped ([0, low_map_gib GiB)), PA >=
 * 4 GiB uses the PML4[256] high direct map (present iff boot_layout.high_ram_gib != 0). */
static inline uint8_t *kva(uint64_t pa) {
    if (pa >= HIGH_DIRECT_PA) return (uint8_t *)(uintptr_t)(pa + HIGH_DIRECT_OFF);
    return (uint8_t *)(uintptr_t)pa;
}

/* Single supported hardware profile. No runtime serial API. */
uint64_t metal_prepare(uint32_t magic, uint32_t mbi);
int metal_pci_init(void);
void initialize_start_page(void *page);
uint32_t arch_pa_bits(void);
uint32_t arch_hypervisor(void);
void metal_boot_report(void);

/* ---- arch.S / trap.S ---- */
void arch_outb(uint32_t port, uint32_t val);
void arch_outw(uint32_t port, uint32_t val);
void arch_outl(uint32_t port, uint32_t val);
uint32_t arch_inb(uint32_t port);
uint32_t arch_inw(uint32_t port);
uint32_t arch_inl(uint32_t port);
void arch_write_cr3(uint64_t pml4);
uint64_t arch_rdtsc(void);
void arch_set_user_segs(uint64_t fs_base);
void arch_set_fs_base(uint64_t fs_base);
void ctx_save_fp(uint8_t *buf);
void ctx_restore_fp(const uint8_t *buf);
void kernel_start_user(void) __attribute__((noreturn));
extern const uint8_t fx_canonical[512];

/* ---- lib.c ---- */
void *memcpy(void *dst, const void *src, size_t n);
void *memset(void *dst, int c, size_t n);
void *memmove(void *dst, const void *src, size_t n);
int memcmp(const void *a, const void *b, size_t n);
void kzero_page(uint64_t pa);
void kcopy_page(uint64_t dst_pa, uint64_t src_pa);
uint64_t kstrnlen(const char *s, uint64_t max);
int kstreq(const char *a, const char *b);
void kernel_panic(void) __attribute__((noreturn));
extern uint8_t kbuf[MAX_IO_CHUNK];

/* ---- paging.c ---- */
uint64_t slot_pml4(uint32_t slot);
void paging_init(void);
void paging_flush(struct proc *p);
int64_t user_map_page(struct proc *p, uint64_t va);
void user_unmap_page(struct proc *p, uint64_t va);
int user_page_mapped(const struct proc *p, uint64_t va);
void user_unmap_range(struct proc *p, uint64_t va, uint64_t len);
uint64_t user_huge_bytes(const struct proc *p);
int user_huge_mapped(const struct proc *p, uint64_t va);
int64_t user_map_huge_page(struct proc *p, uint64_t va);
void user_unmap_huge_range(struct proc *p, uint64_t va, uint64_t len);
void user_unmap_all(struct proc *p);
uint64_t user_va_to_pa(const struct proc *p, uint64_t va);
int64_t user_copy_image(struct proc *dst, const struct proc *src);
int64_t uaccess_ok(const struct proc *p, uint64_t uva, uint64_t len, int write);
int64_t copy_from_user(const struct proc *p, void *kdst, uint64_t uva, uint64_t len);
int64_t copy_to_user(const struct proc *p, uint64_t uva, const void *ksrc, uint64_t len);
int64_t copy_str_from_user(const struct proc *p, char *kdst, uint64_t uva, uint64_t max);

/* ---- elf.c ---- */
enum { ELF_SRC_MEM = 0, ELF_SRC_INODE = 1 };
struct elf_src {
    uint32_t kind;
    uint32_t ino;
    uint64_t pa;
    uint64_t size;
};
struct elf_info {
    uint64_t entry;
    uint64_t brk;
    uint32_t phnum;
    uint32_t pad;
};
int64_t elf_validate(const struct elf_src *src, struct elf_info *info);
int64_t elf_load(struct proc *p, const struct elf_src *src, struct elf_info *info);

/* ---- ramfs.c ---- */
void ramfs_init(uint64_t key_len);
void kernel_main(uint64_t key_len) __attribute__((noreturn));
extern uint32_t ramfs_work_ino;
int ramfs_perm(const struct inode *ino, uint32_t uid, uint32_t want);
int64_t ramfs_read_kernel(uint32_t ino, uint64_t off, uint8_t *dst, uint64_t len);
int64_t ramfs_write_kernel(uint32_t ino, uint64_t off, const uint8_t *src, uint64_t len);
void ramfs_truncate(uint32_t ino);
void ramfs_inode_put(uint32_t ino);
int64_t ramfs_resolve_exec(struct proc *p, uint64_t upath, uint32_t *ino_out);
int64_t sys_open(struct proc *p, uint64_t upath, uint64_t flags, uint64_t mode);
int64_t sys_stat(struct proc *p, uint64_t upath, uint64_t ustat);
int64_t sys_chmod(struct proc *p, uint64_t upath, uint64_t mode);
int64_t sys_getdents64(struct proc *p, uint64_t fd, uint64_t ubuf, uint64_t len);
int64_t sys_mkdir(struct proc *p, uint64_t upath, uint64_t mode);
int64_t sys_rmdir(struct proc *p, uint64_t upath);
int64_t sys_unlink(struct proc *p, uint64_t upath);
int64_t sys_rename(struct proc *p, uint64_t uold, uint64_t unew);
int64_t sys_chdir(struct proc *p, uint64_t upath);
int64_t sys_getcwd(struct proc *p, uint64_t ubuf, uint64_t size);
void fill_stat_inode(struct k_stat *st, uint32_t ino);

/* ---- file.c (fd table, ofiles, pipes, I/O) ---- */
int64_t fd_lookup(const struct proc *p, uint64_t fd, struct ofile **of);
int64_t fd_alloc_slot(const struct proc *p, uint32_t lowest);
int64_t ofile_alloc(uint32_t kind, uint32_t obj, uint32_t oflags);
void ofile_put(uint32_t idx);
void fd_close_all(struct proc *p);
void fd_close_on_exec(struct proc *p);
void fd_fork_copy(struct proc *child, const struct proc *parent);
int64_t pipe_create(uint32_t *rd_of, uint32_t *wr_of);
int64_t sys_read(struct proc *p, uint64_t fd, uint64_t ubuf, uint64_t len);
int64_t sys_write(struct proc *p, uint64_t fd, uint64_t ubuf, uint64_t len);
int64_t sys_readv(struct proc *p, uint64_t fd, uint64_t uiov, uint64_t cnt);
int64_t sys_writev(struct proc *p, uint64_t fd, uint64_t uiov, uint64_t cnt);
int64_t sys_close(struct proc *p, uint64_t fd);
int64_t sys_lseek(struct proc *p, uint64_t fd, uint64_t off, uint64_t whence);
int64_t sys_fstat(struct proc *p, uint64_t fd, uint64_t ustat);
int64_t sys_pipe2(struct proc *p, uint64_t ufds, uint64_t flags);
int64_t sys_dup2(struct proc *p, uint64_t oldfd, uint64_t newfd);
int64_t sys_fcntl(struct proc *p, uint64_t fd, uint64_t cmd, uint64_t arg);
int64_t sys_poll(struct proc *p, uint64_t ufds, uint64_t nfds, uint64_t timeout_ms);

/* ---- proc.c ---- */
void proc_init_boot(uint32_t slot, uint32_t uid, uint32_t can_net, uint32_t can_fs,
                    uint32_t can_fork);
void proc_reset_image_ctx(struct proc *p, uint64_t entry, uint64_t rsp);
void proc_exit(struct proc *p, int32_t status);
int64_t sys_brk(struct proc *p, uint64_t addr);
int64_t sys_mmap(struct proc *p, uint64_t addr, uint64_t len, uint64_t prot, uint64_t flags,
                 uint64_t fd);
int64_t sys_munmap(struct proc *p, uint64_t addr, uint64_t len);
int64_t sys_arch_prctl(struct proc *p, uint64_t code, uint64_t addr);
int64_t sys_fork(struct proc *p);
int64_t sys_execve(struct proc *p, uint64_t upath, uint64_t uargv, uint64_t uenvp);
int64_t sys_wait4(struct proc *p, uint64_t pid, uint64_t ustatus, uint64_t options);
int64_t sys_exit_group(struct proc *p, uint64_t code);
int64_t sys_kill(struct proc *p, uint64_t pid, uint64_t sig);
int64_t sys_getpid(struct proc *p);
uint64_t schedule_and_load(struct trapframe *tf);
uint64_t sched_first(struct trapframe *tf);
uint32_t idle_poll_head(void);
uint32_t idle_poll_once(void);
int64_t proc_boot_image(struct proc *p, uint64_t pa, uint64_t size, const char *argv0);
void proc_save_tf(struct proc *p, const struct trapframe *tf);

/* ---- syscall.c ---- */
int64_t do_syscall(struct proc *p);
uint64_t syscall_dispatch(struct trapframe *tf);
uint64_t fault_dispatch(struct trapframe *tf);
uint64_t trap_bad_resume(struct trapframe *tf);

/* ---- time / rng ---- */
void clock_init(uint64_t epoch_sec);
void clock_set_tsc_mhz(uint64_t mhz);
uint64_t clock_now_ns(void);
int64_t sys_clock_gettime(struct proc *p, uint64_t clk, uint64_t uts);
void rng_init(const uint8_t seed[32]);
void rng_generate(uint8_t *dst, uint64_t len);
int64_t sys_getrandom(struct proc *p, uint64_t ubuf, uint64_t len, uint64_t flags);

/* ---- eth_filter.c (+ runtime filter_cfg block in boot/boot_cfg.c) ---- */
#define POLL_FD_NET 1024     /* poll() pseudo-fd: NIC RX readiness (can_net only) */
struct FilterCfg {
    uint8_t next_hop_mac[6];
    uint8_t nic_mac[6];
    uint32_t local_ip_be;
    uint32_t provider_ip_be;
    uint16_t provider_port_be;
    uint16_t _pad;
};
_Static_assert(sizeof(struct FilterCfg) == 24, "FilterCfg layout");
/* .rodata.metal: MAC/IP/port changes are data-only, zero .text bytes change. */
extern const struct FilterCfg filter_cfg;
uint64_t eth_filter_check(const struct FilterCfg *cfg, const uint8_t *frame, uint64_t len);

/* ---- Inbound frame check and transmit budget (arch/nmi_tx_const.h) ---- */
uint64_t eth_ingress_check(const struct FilterCfg *cfg, const uint8_t *frame, uint64_t len);
uint64_t tx_budget_charge(uint64_t len);
extern const uint64_t tx_limit_frames;
extern const uint64_t tx_limit_bytes;
extern uint64_t tx_used_frames;
extern uint64_t tx_used_bytes;

/* The assembly installer reads only the MAC and 32-bit activation flag. */
struct metal_nic_state {
    struct FilterCfg adopted_filter;
    uint32_t online;
    volatile uint32_t boot_result;
    uint16_t aq_tail, read_seq;
    uint16_t tx_head, tx_tail, rx_head, rx_tail;
    uint32_t enabled_groups;
};
extern struct metal_nic_state metal_nic;

void nic_init(void);
int nic_rx_ready(void);
int nic_tx_space(void);
int64_t sys_net_tx(struct proc *p, uint64_t ubuf, uint64_t len);
int64_t sys_net_rx(struct proc *p, uint64_t ubuf, uint64_t len);

#endif /* FV_KERNEL_H */
