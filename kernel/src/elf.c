/*
 * elf.c: static ELF64 (ET_EXEC, x86-64, no PT_INTERP / PT_DYNAMIC) validation and loading.
 * Every PT_LOAD must lie inside [USER_VA_BASE, USER_MMAP_BASE); pages are zeroed on map and
 * [p_vaddr + p_filesz, p_vaddr + p_memsz) is explicitly zeroed (BSS).
 * elf_validate reads every header byte before elf_load touches the target image, so execve
 * can fail with -ENOEXEC without having destroyed the caller.
 */
#include "kernel.h"

#define EHDR_SIZE  64
#define PHDR_SIZE  56
#define MAX_PHNUM  16
#define PT_LOAD    1
#define PT_DYNAMIC 2
#define PT_INTERP  3

static uint8_t elf_ehdr[EHDR_SIZE];
static uint8_t elf_phdrs[MAX_PHNUM * PHDR_SIZE];

static inline uint16_t rd16(const uint8_t *b) {
    return (uint16_t)(b[0] | ((uint16_t)b[1] << 8));
}
static inline uint32_t rd32(const uint8_t *b) {
    return (uint32_t)b[0] | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) |
           ((uint32_t)b[3] << 24);
}
static inline uint64_t rd64(const uint8_t *b) {
    return (uint64_t)rd32(b) | ((uint64_t)rd32(b + 4) << 32);
}

/* Read exactly len bytes at off from the image source into kernel memory. */
static int64_t src_read(const struct elf_src *s, uint64_t off, uint8_t *dst, uint64_t len) {
    if (len == 0) return 0;
    if (s->kind == ELF_SRC_MEM) {
        if (off > s->size || len > s->size - off) return -ENOEXEC;
        memcpy(dst, kva(s->pa + off), len);
        return 0;
    }
    if (off > s->size || len > s->size - off) return -ENOEXEC;
    int64_t r = ramfs_read_kernel(s->ino, off, dst, len);
    if (r != (int64_t)len) return -ENOEXEC;
    return 0;
}

static int64_t check_phdr(const uint8_t *ph, uint64_t fsize, uint64_t *end_out) {
    uint64_t off = rd64(ph + 8);
    uint64_t va = rd64(ph + 16);
    uint64_t filesz = rd64(ph + 32);
    uint64_t memsz = rd64(ph + 40);
    if (filesz > memsz || memsz == 0) return -ENOEXEC;
    if (off > fsize || filesz > fsize - off) return -ENOEXEC;
    if (va < USER_VA_BASE || va >= USER_MMAP_BASE) return -ENOEXEC;
    if (memsz > USER_MMAP_BASE - va) return -ENOEXEC;
    *end_out = va + memsz;
    return 0;
}

int64_t elf_validate(const struct elf_src *src, struct elf_info *info) {
    if (src->size < EHDR_SIZE) return -ENOEXEC;
    if (src_read(src, 0, elf_ehdr, EHDR_SIZE) != 0) return -ENOEXEC;
    const uint8_t *e = elf_ehdr;
    if (e[0] != 0x7F || e[1] != 'E' || e[2] != 'L' || e[3] != 'F') return -ENOEXEC;
    if (e[4] != 2 || e[5] != 1) return -ENOEXEC;            /* ELFCLASS64, little endian */
    if (rd16(e + 16) != 2 || rd16(e + 18) != 62) return -ENOEXEC; /* ET_EXEC, EM_X86_64 */
    if (rd16(e + 54) != PHDR_SIZE) return -ENOEXEC;
    uint32_t phnum = rd16(e + 56);
    if (phnum == 0 || phnum > MAX_PHNUM) return -ENOEXEC;
    uint64_t phoff = rd64(e + 32);
    if (src_read(src, phoff, elf_phdrs, (uint64_t)phnum * PHDR_SIZE) != 0) return -ENOEXEC;

    uint64_t entry = rd64(e + 24);
    uint64_t brk = 0;
    uint32_t nload = 0;
    uint32_t entry_ok = 0;
    for (uint32_t i = 0; i < phnum; i++) {
        const uint8_t *ph = elf_phdrs + i * PHDR_SIZE;
        uint32_t type = rd32(ph);
        if (type == PT_INTERP || type == PT_DYNAMIC) return -ENOEXEC;
        if (type != PT_LOAD) continue;
        uint64_t end = 0;
        if (check_phdr(ph, src->size, &end) != 0) return -ENOEXEC;
        uint64_t va = rd64(ph + 16);
        if (entry >= va && entry < end) entry_ok = 1;
        if (end > brk) brk = end;
        nload++;
    }
    if (nload == 0 || !entry_ok) return -ENOEXEC;
    info->entry = entry;
    info->brk = (brk + PAGE_SIZE - 1) & PAGE_MASK;
    info->phnum = phnum;
    return 0;
}

static int64_t load_segment(struct proc *p, const struct elf_src *src, const uint8_t *ph) {
    uint64_t off = rd64(ph + 8);
    uint64_t va = rd64(ph + 16);
    uint64_t filesz = rd64(ph + 32);
    uint64_t memsz = rd64(ph + 40);
    for (uint64_t a = va & PAGE_MASK; a < va + memsz; a += PAGE_SIZE) {
        if (user_map_page(p, a) != 0) return -ENOMEM;
    }
    uint64_t done = 0;
    while (done < memsz) {
        uint64_t cur = va + done;
        uint64_t pa = user_va_to_pa(p, cur);
        if (pa == 0) return -EFAULT;
        uint64_t chunk = PAGE_SIZE - (cur & (PAGE_SIZE - 1));
        if (chunk > memsz - done) chunk = memsz - done;
        if (done < filesz) {
            if (chunk > filesz - done) chunk = filesz - done;
            if (src_read(src, off + done, kva(pa), chunk) != 0) return -ENOEXEC;
        } else {
            memset(kva(pa), 0, chunk);
        }
        done += chunk;
    }
    return 0;
}

/* Load the segments validated by the immediately preceding elf_validate(src, info). */
int64_t elf_load(struct proc *p, const struct elf_src *src, struct elf_info *info) {
    for (uint32_t i = 0; i < info->phnum; i++) {
        const uint8_t *ph = elf_phdrs + i * PHDR_SIZE;
        if (rd32(ph) != PT_LOAD) continue;
        int64_t r = load_segment(p, src, ph);
        if (r != 0) return r;
    }
    return 0;
}
