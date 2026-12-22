/*
 * paging.c: per-slot static 4-level page tables and the software PTE validator.
 *
 * Slot i owns PML4/PDPT/PD/32 PTs/32 huge PDs at boot_layout.slot_pml4[i] (one K_SLOT_PT_STRIDE set in the
 * page-table pool, U/S = 0 kernel memory). The user window [USER_VA_BASE, USER_VA_END) is
 * mapped with 4 KiB leaves (PS = 0), non-leaf A = 1, leaf A = 1 / D = 1, U/S = 1, and a
 * present leaf for VA v always
 * points at slot_phys_base(i) + (v - USER_VA_BASE) < slot_phys_base(i) + slot_phys_size(i).
 * The second window uses 2 MiB leaves (PS = 1), backed by the slice after its first 64 MiB.
 * Kernel mappings (PDPT entries for low RAM, PML4[256] high map) are shared U/S = 0 tables,
 * copied from the kernel roots after both supervisor MMIO mappings are present.
 *
 * The kernel never dereferences user virtual addresses: copy_{from,to}_user validate every
 * leaf PTE in software (P, U/S, R/W, address inside the slot) and access the physical page
 * through the U/S = 0 kernel direct map, so a bad user pointer yields -EFAULT and ring 0
 * never takes a page fault.
 */
#include "kernel.h"

static inline uint64_t slot_tables(uint32_t slot) {
    return boot_layout.slot_pml4[slot] - K_SLOT_PML4_OFF;
}

__attribute__((section(".text.slot_pml4")))
uint64_t slot_pml4(uint32_t slot) {
    return boot_layout.slot_pml4[slot];
}

/* Linear view of the 32 contiguous 4 KiB PT pages (16384 leaf entries = 64 MiB). */
static inline uint64_t *slot_ptes(uint32_t slot) {
    return (uint64_t *)kva(slot_tables(slot) + K_SLOT_PT_OFF);
}

/* Linear view of the 32 contiguous 2 MiB huge PD pages (16384 PDEs = 32 GiB max). */
static inline uint64_t *slot_huge_pdes(uint32_t slot) {
    return (uint64_t *)kva(slot_tables(slot) + K_SLOT_HUGE_PD_OFF);
}

/* Number of 2 MiB huge pages available to slot (clamped to 32 GiB and physical slice). */
static inline uint64_t slot_huge_pages(uint32_t slot) {
    uint64_t sz = slot_phys_size(slot);
    if (sz <= USER_WINDOW_SIZE) return 0;
    uint64_t n = (sz - USER_WINDOW_SIZE) >> 21;
    return n > USER_HUGE_MAX_PAGES ? USER_HUGE_MAX_PAGES : n;
}

static inline uint32_t proc_slot(const struct proc *p) {
    return (uint32_t)(p - procs);
}

/* Out of line to keep the original paging_init and subsequent metal PCs. */
__attribute__((noinline, section(".text.slot_init")))
static void init_slot_tables(uint32_t slot) {
    uint64_t base = slot_tables(slot);
    for (uint64_t off = 0; off < K_SLOT_HUGE_PD_OFF + K_SLOT_HUGE_NPD * PAGE_SIZE; off += PAGE_SIZE) {
        kzero_page(base + off);
    }
    uint64_t *pml4 = (uint64_t *)kva(base + K_SLOT_PML4_OFF);
    uint64_t *pdpt = (uint64_t *)kva(base + K_SLOT_PDPT_OFF);
    uint64_t *pd = (uint64_t *)kva(base + K_SLOT_PD_OFF);
    const uint64_t *kpml4 = (const uint64_t *)kva(kernel_pml4());
    const uint64_t *kpdpt = (const uint64_t *)kva(boot_layout.pt_phys_base + K_KPDPT_LOW_OFF);

    pml4[0] = (base + K_SLOT_PDPT_OFF) | PTE_UNONLEAF;
    pml4[K_HIGH_PML4_IDX] = kpml4[K_HIGH_PML4_IDX];  /* shared U/S = 0 high map (0 if none) */
    pdpt[0] = kpdpt[0];
    pdpt[2] = kpdpt[2];
    pdpt[3] = kpdpt[3];
    pdpt[(USER_VA_BASE >> 30) & 511] = (base + K_SLOT_PD_OFF) | PTE_UNONLEAF;
    for (uint32_t k = 0; k < K_SLOT_NPT; k++) {
        pd[k] = (base + K_SLOT_PT_OFF + (uint64_t)k * PAGE_SIZE) | PTE_UNONLEAF;
    }
    for (uint32_t k = 0; k < K_SLOT_HUGE_NPD; k++) {
        pdpt[K_SLOT_HUGE_PDPT_IDX + k] =
            (base + K_SLOT_HUGE_PD_OFF + (uint64_t)k * PAGE_SIZE) | PTE_UNONLEAF;
    }
}

_Static_assert(K_KPD_LOW_OFF + 4 * PAGE_SIZE <= K_KPT_UART_OFF &&
               K_KPT_UART_OFF + PAGE_SIZE <= K_PT_ZERO_BYTES &&
               K_PT_ZERO_BYTES <= K_KPT_LOW_OFF, "boot clear covers both MMIO PTs");
_Static_assert((K_METAL_BAR0 >> 30) == 2 && (K_METAL_UART >> 30) == 3 && USER_VA_BASE >> 30 == 4,
               "supervisor device roots below user window");
_Static_assert(K_METAL_BAR_SIZE == 2 * PAGE_SIZE && !(K_METAL_BAR0 & 0x1fffff) &&
               !(K_METAL_UART & 0x1fffff), "both start at leaf zero");

/* Supervisor-only, NX, PAT index 3 (inherited UC). _start32 cleared
 * both leaf tables and the two unused low PD pages. */
__attribute__((section(".text.paging_init")))
void paging_init(void) {
    uint64_t base = boot_layout.pt_phys_base;
    uint64_t *pdpt = (void *)kva(base + K_KPDPT_LOW_OFF);
    uint64_t nic_pd = base + K_KPD_LOW_OFF + 2 * PAGE_SIZE;
    uint64_t uart_pd = base + K_KPD_LOW_OFF + 3 * PAGE_SIZE;
    uint64_t nic_pt = base + K_KPT_MMIO_OFF;
    uint64_t uart_pt = base + K_KPT_UART_OFF;
    uint64_t *nic = (void *)kva(nic_pt);
    nic[0] = K_METAL_BAR0 | PTE_KMMIO | PTE_XD;
    nic[1] = (K_METAL_BAR0 + PAGE_SIZE) | PTE_KMMIO | PTE_XD;
    *(uint64_t *)kva(uart_pt) = K_METAL_UART | PTE_KMMIO | PTE_XD;
    ((uint64_t *)kva(nic_pd))[(K_METAL_BAR0 >> 21) & 511] = nic_pt | PTE_KNONLEAF;
    ((uint64_t *)kva(uart_pd))[(K_METAL_UART >> 21) & 511] = uart_pt | PTE_KNONLEAF;
    pdpt[2] = nic_pd | PTE_KNONLEAF;
    pdpt[3] = uart_pd | PTE_KNONLEAF;
    for (uint32_t s = 0; s < MAX_PROCS; s++) init_slot_tables(s);
}

/* MOV CR3 reload after an unmap of the running task's tables (single core, PCID = 0, G = 0). */
void paging_flush(struct proc *p) {
    if (cur_slot == proc_slot(p)) arch_write_cr3(p->cr3);
}

static inline int window_ok(uint64_t va) {
    return va >= USER_VA_BASE && va < USER_VA_END;
}

int user_page_mapped(const struct proc *p, uint64_t va) {
    if (!window_ok(va)) return 0;
    uint64_t idx = (va - USER_VA_BASE) >> 12;
    return (slot_ptes(proc_slot(p))[idx] & PTE_P) != 0;
}

/* Map one zeroed page at page-aligned va (no-op if already mapped). */
int64_t user_map_page(struct proc *p, uint64_t va) {
    if (!window_ok(va) || (va & (PAGE_SIZE - 1)) != 0) return -EINVAL;
    uint32_t slot = proc_slot(p);
    uint64_t idx = (va - USER_VA_BASE) >> 12;
    uint64_t *pte = &slot_ptes(slot)[idx];
    if ((*pte & PTE_P) != 0) return 0;
    uint64_t pa = slot_phys_base(slot) + (va - USER_VA_BASE);
    kzero_page(pa);
    *pte = pa | PTE_ULEAF;
    p->mapped_pages++;
    return 0;
}

void user_unmap_page(struct proc *p, uint64_t va) {
    if (!window_ok(va)) return;
    uint64_t idx = (va - USER_VA_BASE) >> 12;
    uint64_t *pte = &slot_ptes(proc_slot(p))[idx];
    if ((*pte & PTE_P) != 0) {
        *pte = 0;
        p->mapped_pages--;
    }
}

void user_unmap_range(struct proc *p, uint64_t va, uint64_t len) {
    uint64_t end = va + len;
    if (va < USER_VA_BASE) va = USER_VA_BASE;
    if (end > USER_VA_END || end < va) end = USER_VA_END;
    for (uint64_t a = va & PAGE_MASK; a < end; a += PAGE_SIZE) user_unmap_page(p, a);
    paging_flush(p);
}

__attribute__((section(".text.huge")))
uint64_t user_huge_bytes(const struct proc *p) {
    return slot_huge_pages(proc_slot(p)) * HUGE_PAGE_SIZE;
}

__attribute__((section(".text.huge")))
int user_huge_mapped(const struct proc *p, uint64_t va) {
    uint32_t slot = proc_slot(p);
    if (va < USER_HUGE_BASE) return 0;
    uint64_t idx = (va - USER_HUGE_BASE) >> 21;
    if (idx >= slot_huge_pages(slot)) return 0;
    return (slot_huge_pdes(slot)[idx] & PTE_P) != 0;
}

/* Map one zeroed 2 MiB huge page at 2-MiB-aligned va inside the compute arena. */
__attribute__((section(".text.huge")))
int64_t user_map_huge_page(struct proc *p, uint64_t va) {
    uint32_t slot = proc_slot(p);
    if (va < USER_HUGE_BASE || (va & (HUGE_PAGE_SIZE - 1)) != 0) return -EINVAL;
    uint64_t idx = (va - USER_HUGE_BASE) >> 21;
    if (idx >= slot_huge_pages(slot)) return -ENOMEM;
    uint64_t *pde = &slot_huge_pdes(slot)[idx];
    if ((*pde & PTE_P) != 0) return 0;
    uint64_t pa = slot_phys_base(slot) + USER_WINDOW_SIZE + idx * HUGE_PAGE_SIZE;
    for (uint64_t off = 0; off < HUGE_PAGE_SIZE; off += PAGE_SIZE) {
        kzero_page(pa + off);
    }
    *pde = pa | PTE_ULEAF_2M;
    p->mapped_pages += HUGE_SUBPAGES;
    return 0;
}

__attribute__((section(".text.huge")))
void user_unmap_huge_range(struct proc *p, uint64_t va, uint64_t len) {
    uint32_t slot = proc_slot(p);
    uint64_t limit = USER_HUGE_BASE + slot_huge_pages(slot) * HUGE_PAGE_SIZE;
    uint64_t end = va + len;
    if (va < USER_HUGE_BASE) va = USER_HUGE_BASE;
    if (end > limit || end < va) end = limit;
    uint64_t *pdes = slot_huge_pdes(slot);
    for (uint64_t a = va & HUGE_PAGE_MASK; a < end; a += HUGE_PAGE_SIZE) {
        uint64_t *pde = &pdes[(a - USER_HUGE_BASE) >> 21];
        if ((*pde & PTE_P) != 0) {
            *pde = 0;
            p->mapped_pages -= HUGE_SUBPAGES;
        }
    }
    paging_flush(p);
}

/* The leaf arrays are contiguous. Clear both before a single CR3 reload. */
void user_unmap_all(struct proc *p) {
    uint64_t *leaves = slot_ptes(proc_slot(p));
    for (uint64_t i = 0; i < USER_WINDOW_PAGES + USER_HUGE_MAX_PAGES; i++) leaves[i] = 0;
    p->mapped_pages = 0;
    paging_flush(p);
}

/* Validated translation: PA of va (4 KiB base window or 2 MiB compute arena), or 0 if invalid. */
__attribute__((noinline, section(".text.huge")))
static uint64_t translate_leaf(uint32_t slot, uint64_t va) {
    uint64_t lo = slot_phys_base(slot);
    uint64_t sz = slot_phys_size(slot);
    if (window_ok(va)) {
        uint64_t pte = slot_ptes(slot)[(va - USER_VA_BASE) >> 12];
        if ((pte & (PTE_P | PTE_US)) != (PTE_P | PTE_US)) return 0;
        uint64_t pa = pte & PTE_ADDR_MASK;
        if (pa < lo || pa >= lo + sz) return 0;
        return pa + (va & (PAGE_SIZE - 1));
    }
    if (va >= USER_HUGE_BASE) {
        uint64_t idx = (va - USER_HUGE_BASE) >> 21;
        if (idx >= slot_huge_pages(slot)) return 0;
        uint64_t pde = slot_huge_pdes(slot)[idx];
        if ((pde & (PTE_P | PTE_US | PTE_PS)) != (PTE_P | PTE_US | PTE_PS)) return 0;
        uint64_t pa = pde & PTE_ADDR_MASK;
        if ((pa & (HUGE_PAGE_SIZE - 1)) != 0 || pa < lo + USER_WINDOW_SIZE ||
            pa + HUGE_PAGE_SIZE > lo + sz)
            return 0;
        return pa + (va & (HUGE_PAGE_SIZE - 1));
    }
    return 0;
}

__attribute__((section(".text.user_va_to_pa")))
uint64_t user_va_to_pa(const struct proc *p, uint64_t va) {
    return translate_leaf(proc_slot(p), va);
}

/* fork: eager copy of the parent's active mapped 4 KiB and 2 MiB pages into the child's slot. */
__attribute__((noinline, section(".text.huge_proc")))
static int64_t copy_leaves(uint32_t ds, uint32_t ss) {
    uint64_t dhp = slot_huge_pages(ds);
    uint64_t shp = slot_huge_pages(ss);
    const uint64_t *sh = slot_huge_pdes(ss);
    for (uint64_t i = dhp; i < shp; i++) {
        if ((sh[i] & PTE_P) != 0) return -ENOMEM;
    }
    const uint64_t *sp = slot_ptes(ss);
    uint64_t *dp = slot_ptes(ds);
    uint64_t dbase = slot_phys_base(ds);
    for (uint64_t i = 0; i < USER_WINDOW_PAGES; i++) {
        dp[i] = 0;
        if ((sp[i] & PTE_P) != 0) {
            uint64_t dpa = dbase + i * PAGE_SIZE;
            kcopy_page(dpa, sp[i] & PTE_ADDR_MASK);
            dp[i] = dpa | PTE_ULEAF;
        }
    }
    uint64_t *dh = slot_huge_pdes(ds);
    for (uint64_t i = 0; i < USER_HUGE_MAX_PAGES; i++) {
        dh[i] = 0;
        if (i < shp && (sh[i] & PTE_P) != 0) {
            uint64_t spa = sh[i] & PTE_ADDR_MASK;
            uint64_t dpa = dbase + USER_WINDOW_SIZE + i * HUGE_PAGE_SIZE;
            for (uint64_t off = 0; off < HUGE_PAGE_SIZE; off += PAGE_SIZE) {
                kcopy_page(dpa + off, spa + off);
            }
            dh[i] = dpa | PTE_ULEAF_2M;
        }
    }
    return 0;
}

__attribute__((section(".text.user_copy_image")))
int64_t user_copy_image(struct proc *dst, const struct proc *src) {
    uint32_t ds = proc_slot(dst);
    if (src->mapped_pages * PAGE_SIZE > slot_phys_size(ds)) return -ENOMEM;
    if (copy_leaves(ds, proc_slot(src)) != 0) return -ENOMEM;
    dst->mapped_pages = src->mapped_pages;
    return 0;
}

/* Range + PTE/PDE validation of [uva, uva + len) before any byte is touched. */
__attribute__((noinline, section(".text.huge")))
static int64_t check_leaves(uint32_t slot, uint64_t uva, uint64_t end, int write) {
    if (uva >= USER_VA_BASE && end <= USER_VA_END) {
        const uint64_t *ptes = slot_ptes(slot);
        uint64_t need = PTE_P | PTE_US | (write ? PTE_RW : 0);
        for (uint64_t a = uva & PAGE_MASK; a < end; a += PAGE_SIZE) {
            if ((ptes[(a - USER_VA_BASE) >> 12] & need) != need) return -EFAULT;
        }
        return 0;
    }
    uint64_t hlim = USER_HUGE_BASE + slot_huge_pages(slot) * HUGE_PAGE_SIZE;
    if (uva >= USER_HUGE_BASE && end <= hlim) {
        const uint64_t *pdes = slot_huge_pdes(slot);
        uint64_t need = PTE_P | PTE_US | PTE_PS | (write ? PTE_RW : 0);
        for (uint64_t a = uva & HUGE_PAGE_MASK; a < end; a += HUGE_PAGE_SIZE) {
            if ((pdes[(a - USER_HUGE_BASE) >> 21] & need) != need) return -EFAULT;
        }
        return 0;
    }
    return -EFAULT;
}

__attribute__((section(".text.uaccess_ok")))
int64_t uaccess_ok(const struct proc *p, uint64_t uva, uint64_t len, int write) {
    if (len == 0) return 0;
    if (len > UINT64_MAX - uva) return -EFAULT;
    return check_leaves(proc_slot(p), uva, uva + len, write);
}

__attribute__((section(".text.copy_from_user")))
int64_t copy_from_user(const struct proc *p, void *kdst, uint64_t uva, uint64_t len) {
    if (uaccess_ok(p, uva, len, 0) != 0) return -EFAULT;
    uint8_t *d = (uint8_t *)kdst;
    while (len > 0) {
        uint64_t pa = user_va_to_pa(p, uva);
        if (pa == 0) return -EFAULT;
        uint64_t chunk = PAGE_SIZE - (uva & (PAGE_SIZE - 1));
        if (chunk > len) chunk = len;
        memcpy(d, kva(pa), chunk);
        d += chunk;
        uva += chunk;
        len -= chunk;
    }
    return 0;
}

__attribute__((section(".text.copy_to_user")))
int64_t copy_to_user(const struct proc *p, uint64_t uva, const void *ksrc, uint64_t len) {
    if (uaccess_ok(p, uva, len, 1) != 0) return -EFAULT;
    const uint8_t *s = (const uint8_t *)ksrc;
    while (len > 0) {
        uint64_t pa = user_va_to_pa(p, uva);
        if (pa == 0) return -EFAULT;
        uint64_t chunk = PAGE_SIZE - (uva & (PAGE_SIZE - 1));
        if (chunk > len) chunk = len;
        memcpy(kva(pa), s, chunk);
        s += chunk;
        uva += chunk;
        len -= chunk;
    }
    return 0;
}

/* NUL-terminated string of at most max-1 bytes; -EFAULT or -EINVAL (too long). */
__attribute__((section(".text.copy_str_from_user")))
int64_t copy_str_from_user(const struct proc *p, char *kdst, uint64_t uva, uint64_t max) {
    for (uint64_t i = 0; i < max; i++) {
        uint64_t pa = user_va_to_pa(p, uva + i);
        if (pa == 0) return -EFAULT;
        char c = (char)*kva(pa);
        kdst[i] = c;
        if (c == 0) return (int64_t)i;
    }
    return -EINVAL;
}
