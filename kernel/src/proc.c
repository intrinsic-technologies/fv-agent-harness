/*
 * proc.c: procs[16] (slot i == static physical slice i), fork / execve / wait4 / kill /
 * exit_group, anonymous memory, and the cooperative scheduler.
 *
 *  - Slot 0 (service): can_net = 1, can_fs = 0, can_fork = 0, uid 1. Slot 1 (tools): can_net = 0,
 *    can_fs = 1, can_fork = 1, uid 2. Slot 2 is the controller (core).
 *    Children never get can_net and cannot replace a boot role.
 *  - fork copies only active mapped pages into the child slot (atomic -ENOMEM) and the
 *    parent's live FXSAVE image; execve scrubs GPRs, FS/GS and the FP image.
 *  - Only read, write, readv, writev, wait4 and poll can wait. The dispatcher
 *    parks the caller with its arguments intact. With nothing runnable the CPU
 *    spins in idle_poll_head (IF = 0, never HLT).
 */
#include "kernel.h"

#define MAP_FIXED     0x10
#define MAP_ANONYMOUS 0x20
#define WNOHANG       1
#define SIGKILL_NR    9
#define EXEC_MAX_ARGS 32
#define EXEC_STRBUF   MAX_IO_CHUNK

struct proc procs[MAX_PROCS];
uint32_t cur_slot = K_NONE;
static uint32_t fpu_owner = K_NONE;
static uint32_t next_pid = 1;

/* Canonical valid masked FXSAVE image: FCW = 0x037F, FTW = empty, MXCSR = 0x1F80, XMM = 0. */
const uint8_t fx_canonical[512] __attribute__((aligned(16))) = {
    [0] = 0x7F, [1] = 0x03, [24] = 0x80, [25] = 0x1F,
};

static uint8_t exec_strbuf[EXEC_STRBUF];
static uint64_t exec_stroff[EXEC_MAX_ARGS];
static uint64_t exec_strlen;
static uint32_t exec_argc;
static uint32_t exec_envc;
static uint64_t exec_vec[EXEC_MAX_ARGS + 8];

static inline uint32_t slot_of(const struct proc *p) {
    return (uint32_t)(p - procs);
}

/* All callers copy between distinct frames. Traverse object bytes so the
 * register fields need no array alias. A constant-width copy per iteration
 * keeps a single bounded loop on the GPR-only target. */
static inline void tf_copy(struct trapframe *d, const struct trapframe *s) {
    unsigned char *dst = (unsigned char *)d;
    const unsigned char *src = (const unsigned char *)s;
    for (uint32_t i = 0; i < TF_QWORDS; ++i) {
        __builtin_memcpy(dst + i * 8, src + i * 8, 8);
    }
}

static void proc_free(struct proc *q) {
    q->state = P_FREE;
    q->pid = 0;
    q->ppid = 0;
}

void proc_init_boot(uint32_t slot, uint32_t uid, uint32_t can_net, uint32_t can_fs,
                    uint32_t can_fork) {
    struct proc *p = &procs[slot];
    memset(p, 0, sizeof(*p));
    p->state = P_RUNNABLE;
    p->pid = next_pid++;
    p->uid = uid;
    p->can_net = can_net;
    p->can_fs = can_fs;
    p->can_fork = can_fork;
    p->cr3 = slot_pml4(slot);
    p->cwd = INO_ROOT;
    inodes[INO_ROOT].open_refs++;
    memcpy(p->fx, fx_canonical, sizeof(p->fx));
}

/* Fresh image context: every GPR zero, RFLAGS = 0x2, FS/GS base 0, canonical FP image. */
void proc_reset_image_ctx(struct proc *p, uint64_t entry, uint64_t rsp) {
    memset(&p->tf, 0, sizeof(p->tf));
    p->tf.rip = entry;
    p->tf.rsp = rsp;
    p->tf.cs = USER_CS;
    p->tf.ss = USER_SS;
    p->tf.rflags = RFLAGS_FIXED1;
    p->fs_base = 0;
    memcpy(p->fx, fx_canonical, sizeof(p->fx));
    p->resume_iret = 1;
    uint32_t s = slot_of(p);
    if (fpu_owner == s) fpu_owner = K_NONE;
    if (cur_slot == s) arch_set_user_segs(0);
}

void proc_exit(struct proc *p, int32_t status) {
    uint32_t s = slot_of(p);
    fd_close_all(p);
    uint32_t cwd = p->cwd;
    p->cwd = INO_ROOT;
    inodes[cwd].open_refs--;
    ramfs_inode_put(cwd);
    user_unmap_all(p);
    if (fpu_owner == s) fpu_owner = K_NONE;
    if (cur_slot == s) {
        arch_write_cr3(kernel_pml4());
        cur_slot = K_NONE;
    }
    for (uint32_t i = 0; i < MAX_PROCS; i++) {
        struct proc *q = &procs[i];
        if (q->state == P_FREE || q->ppid != p->pid) continue;
        q->ppid = 0;                               /* orphan: auto-reaped */
        if (q->state == P_ZOMBIE) proc_free(q);
    }
    p->exit_status = status;
    if (p->ppid == 0) proc_free(p);
    else p->state = P_ZOMBIE;
}

/* ---------------------------------------------------------------------------------- */
/* Anonymous memory                                                                    */
/* ---------------------------------------------------------------------------------- */

static inline uint64_t page_up(uint64_t v) {
    return (v + PAGE_SIZE - 1) & PAGE_MASK;
}

int64_t sys_brk(struct proc *p, uint64_t addr) {
    if (addr < p->brk_start || addr > USER_MMAP_BASE) return (int64_t)p->brk_cur;
    uint64_t newtop = page_up(addr);
    uint64_t oldtop = page_up(p->brk_cur);
    if (newtop > oldtop) {
        for (uint64_t a = oldtop; a < newtop; a += PAGE_SIZE) {
            if (user_map_page(p, a) != 0) {
                user_unmap_range(p, oldtop, a - oldtop);
                return (int64_t)p->brk_cur;
            }
        }
    } else if (newtop < oldtop) {
        user_unmap_range(p, newtop, oldtop - newtop);
    }
    p->brk_cur = addr;
    return (int64_t)addr;
}

static inline uint64_t huge_up(uint64_t v) {
    return (v + HUGE_PAGE_SIZE - 1) & HUGE_PAGE_MASK;
}

static int64_t map_range(struct proc *p, uint64_t va, uint64_t size) {
    for (uint64_t a = va; a < va + size; a += PAGE_SIZE) {
        if (user_map_page(p, a) != 0) return -ENOMEM;
    }
    return (int64_t)va;
}

__attribute__((section(".text.huge_proc")))
static int64_t map_huge_range(struct proc *p, uint64_t va, uint64_t size) {
    for (uint64_t a = va; a < va + size; a += HUGE_PAGE_SIZE) {
        if (user_map_huge_page(p, a) != 0) {
            user_unmap_huge_range(p, va, a - va);
            return -ENOMEM;
        }
    }
    return (int64_t)va;
}

/* Keep the syscall entries and all callers at their original PCs. The
 * expanded range selection and unmapping logic live after metal text. */
__attribute__((noinline, section(".text.huge_proc")))
static int64_t mmap_anon(struct proc *p, uint64_t addr, uint64_t len, int fixed) {
    if (fixed && addr < USER_HUGE_BASE) {
        if (addr & (PAGE_SIZE - 1)) return -EINVAL;
        if (addr < USER_MMAP_BASE || addr >= USER_STACK_BOTTOM || len > USER_STACK_BOTTOM - addr)
            return -ENOMEM;
        uint64_t size = page_up(len);
        user_unmap_range(p, addr, size);
        return map_range(p, addr, size);
    }
    if (!fixed && len < HUGE_PAGE_SIZE) {
        uint64_t size = page_up(len);
        uint64_t run = 0;
        for (uint64_t a = USER_MMAP_BASE; a < USER_STACK_BOTTOM; a += PAGE_SIZE) {
            run = user_page_mapped(p, a) ? 0 : run + PAGE_SIZE;
            if (run == size) return map_range(p, a + PAGE_SIZE - size, size);
        }
    }

    /* Validate before rounding. Both arena boundaries are 2 MiB aligned. */
    uint64_t end = USER_HUGE_BASE + user_huge_bytes(p);
    if (fixed) {
        if (addr & (HUGE_PAGE_SIZE - 1)) return -EINVAL;
        if (addr >= end || len > end - addr) return -ENOMEM;
        uint64_t size = huge_up(len);
        user_unmap_huge_range(p, addr, size);
        return map_huge_range(p, addr, size);
    }
    if (len > end - USER_HUGE_BASE) return -ENOMEM;
    uint64_t size = huge_up(len);
    uint64_t run = 0;
    for (uint64_t a = USER_HUGE_BASE; a < end; a += HUGE_PAGE_SIZE) {
        run = user_huge_mapped(p, a) ? 0 : run + HUGE_PAGE_SIZE;
        if (run == size) return map_huge_range(p, a + HUGE_PAGE_SIZE - size, size);
    }
    return -ENOMEM;
}

int64_t sys_mmap(struct proc *p, uint64_t addr, uint64_t len, uint64_t prot, uint64_t flags,
                 uint64_t fd) {
    (void)prot;
    (void)fd;
    if (len == 0 || (flags & MAP_ANONYMOUS) == 0) return -EINVAL;
    return mmap_anon(p, addr, len, (flags & MAP_FIXED) != 0);
}

__attribute__((noinline, section(".text.huge_proc")))
static int64_t munmap_anon(struct proc *p, uint64_t addr, uint64_t len) {
    if (addr >= USER_VA_BASE && addr < USER_VA_END && len <= USER_VA_END - addr) {
        user_unmap_range(p, addr, page_up(len));
        return 0;
    }
    uint64_t end = USER_HUGE_BASE + user_huge_bytes(p);
    if (addr < USER_HUGE_BASE || (addr & (HUGE_PAGE_SIZE - 1)) ||
        addr >= end || len > end - addr) return -EINVAL;
    user_unmap_huge_range(p, addr, huge_up(len));
    return 0;
}

__attribute__((section(".text.sys_munmap")))
int64_t sys_munmap(struct proc *p, uint64_t addr, uint64_t len) {
    if ((addr & (PAGE_SIZE - 1)) != 0 || len == 0) return -EINVAL;
    return munmap_anon(p, addr, len);
}

#pragma clang section text=".text.proc_tail"
int64_t sys_arch_prctl(struct proc *p, uint64_t code, uint64_t addr) {
    if (code != ARCH_SET_FS) return -EINVAL;
    if (addr >= USER_CANON_LIMIT) return -EINVAL;
    p->fs_base = addr;
    if (cur_slot == slot_of(p)) arch_set_fs_base(addr);
    return 0;
}

/* ---------------------------------------------------------------------------------- */
/* fork / execve / wait4 / exit_group / kill                                           */
/* ---------------------------------------------------------------------------------- */

int64_t sys_fork(struct proc *p) {
    if (!p->can_fork) return -EPERM;
    if (next_pid >= 0x7FFFFFFFu) return -EAGAIN;
    uint32_t cs = K_NONE;
    uint32_t first = FIRST_CHILD_SLOT;
    for (uint32_t i = first; i < MAX_PROCS; i++) {
        if (procs[i].state == P_FREE) {
            cs = i;
            break;
        }
    }
    if (cs == K_NONE) return -EAGAIN;
    struct proc *c = &procs[cs];
    if (fpu_owner == slot_of(p)) ctx_save_fp(p->fx);   /* capture the live FP image */
    int64_t r = user_copy_image(c, p);
    if (r != 0) return r;
    memcpy(c->fx, p->fx, sizeof(c->fx));
    tf_copy(&c->tf, &p->tf);
    c->tf.rax = 0;
    c->pid = next_pid++;
    c->ppid = p->pid;
    c->uid = p->uid;
    c->can_net = 0;                                   /* never inherited past slot 0 */
    c->can_fs = p->can_fs;
    c->can_fork = p->can_fork;
    c->resume_iret = 0;
    c->exit_status = 0;
    c->cr3 = slot_pml4(cs);
    c->fs_base = p->fs_base;
    c->brk_start = p->brk_start;
    c->brk_cur = p->brk_cur;
    c->poll_deadline = 0;
    c->cwd = p->cwd;
    inodes[c->cwd].open_refs++;
    fd_fork_copy(c, p);
    c->state = P_RUNNABLE;
    return (int64_t)c->pid;
}

static void exec_args_reset(void) {
    exec_strlen = 0;
    exec_argc = 0;
    exec_envc = 0;
}

static int64_t exec_copy_vec(struct proc *p, uint64_t uvec, uint32_t *count) {
    if (uvec == 0) return 0;
    for (uint32_t i = 0; i < EXEC_MAX_ARGS; i++) {
        uint64_t ptr;
        if (copy_from_user(p, &ptr, uvec + 8ULL * i, 8) != 0) return -EFAULT;
        if (ptr == 0) return 0;
        uint32_t n = exec_argc + exec_envc;
        if (n >= EXEC_MAX_ARGS) return -EINVAL;
        int64_t r = copy_str_from_user(p, (char *)exec_strbuf + exec_strlen, ptr,
                                       EXEC_STRBUF - exec_strlen);
        if (r < 0) return r;
        exec_stroff[n] = exec_strlen;
        exec_strlen += (uint64_t)r + 1;
        (*count)++;
    }
    return -EINVAL;
}

static void exec_add_kernel_arg(const char *s) {
    uint64_t n = kstrnlen(s, 63);
    if (exec_argc >= EXEC_MAX_ARGS || exec_strlen + n + 1 > EXEC_STRBUF) return;
    memcpy(exec_strbuf + exec_strlen, s, n);
    exec_strbuf[exec_strlen + n] = 0;
    exec_stroff[exec_argc] = exec_strlen;
    exec_strlen += n + 1;
    exec_argc++;
}

/* SysV initial stack: argc, argv[], NULL, envp[], NULL, AT_NULL auxv; RSP 16-byte aligned. */
static int64_t exec_setup_stack(struct proc *p, uint64_t *sp_out) {
    for (uint64_t a = USER_STACK_BOTTOM; a < USER_STACK_TOP; a += PAGE_SIZE) {
        if (user_map_page(p, a) != 0) return -ENOMEM;
    }
    uint64_t sp = (USER_STACK_TOP - exec_strlen) & ~15ULL;
    uint64_t strs = sp;
    if (copy_to_user(p, strs, exec_strbuf, exec_strlen) != 0) return -EFAULT;
    uint32_t n = 0;
    uint32_t total = exec_argc + exec_envc;
    exec_vec[n++] = exec_argc;
    for (uint32_t i = 0; i < exec_argc; i++) exec_vec[n++] = strs + exec_stroff[i];
    exec_vec[n++] = 0;
    for (uint32_t i = exec_argc; i < total; i++) exec_vec[n++] = strs + exec_stroff[i];
    exec_vec[n++] = 0;
    exec_vec[n++] = 0;      /* AT_NULL */
    exec_vec[n++] = 0;
    sp = (sp - 8ULL * n) & ~15ULL;
    if (copy_to_user(p, sp, exec_vec, 8ULL * n) != 0) return -EFAULT;
    *sp_out = sp;
    return 0;
}

/* Replace p's image with the validated ELF (point of no return for execve). */
static int64_t image_commit(struct proc *p, const struct elf_src *src, struct elf_info *info) {
    user_unmap_all(p);
    int64_t r = elf_load(p, src, info);
    if (r != 0) return r;
    uint64_t sp;
    r = exec_setup_stack(p, &sp);
    if (r != 0) return r;
    proc_reset_image_ctx(p, info->entry, sp);
    p->brk_start = info->brk;
    p->brk_cur = info->brk;
    return 0;
}

/* Load one boot role from its own Multiboot module. */
int64_t proc_boot_image(struct proc *p, uint64_t pa, uint64_t size, const char *argv0) {
    struct elf_src src = {ELF_SRC_MEM, 0, pa, size};
    struct elf_info info;
    int64_t r = elf_validate(&src, &info);
    if (r != 0) return r;
    exec_args_reset();
    exec_add_kernel_arg(argv0);
    return image_commit(p, &src, &info);
}

int64_t sys_execve(struct proc *p, uint64_t upath, uint64_t uargv, uint64_t uenvp) {
    if (!p->can_fs) return -EACCES;
    uint32_t ino;
    int64_t r = ramfs_resolve_exec(p, upath, &ino);     /* X permission before any load */
    if (r != 0) return r;
    exec_args_reset();
    r = exec_copy_vec(p, uargv, &exec_argc);
    if (r != 0) return r;
    r = exec_copy_vec(p, uenvp, &exec_envc);
    if (r != 0) return r;
    struct elf_src src = {ELF_SRC_INODE, ino, 0, inodes[ino].size};
    struct elf_info info;
    r = elf_validate(&src, &info);
    if (r != 0) return r;
    fd_close_on_exec(p);
    r = image_commit(p, &src, &info);
    if (r != 0) proc_exit(p, SIGKILL_NR);
    return 0;
}

int64_t sys_wait4(struct proc *p, uint64_t pid, uint64_t ustatus, uint64_t options) {
    int32_t target = (int32_t)pid;
    uint32_t found = 0;
    for (uint32_t i = 0; i < MAX_PROCS; i++) {
        struct proc *q = &procs[i];
        if (q->state == P_FREE || q->ppid != p->pid) continue;
        if (target > 0 && q->pid != (uint32_t)target) continue;
        found = 1;
        if (q->state != P_ZOMBIE) continue;
        if (ustatus != 0) {
            int32_t st = q->exit_status;
            if (copy_to_user(p, ustatus, &st, sizeof(st)) != 0) return -EFAULT;
        }
        int64_t rp = (int64_t)q->pid;
        proc_free(q);
        return rp;
    }
    if (!found) return -ECHILD;
    if ((options & WNOHANG) != 0) return 0;
    return K_BLOCK;
}

int64_t sys_exit_group(struct proc *p, uint64_t code) {
    proc_exit(p, (int32_t)((code & 0xFFu) << 8));
    return 0;
}

int64_t sys_kill(struct proc *p, uint64_t pid, uint64_t sig) {
    if (sig != 0 && sig != SIGKILL_NR) return -EINVAL;
    int32_t target = (int32_t)pid;
    if (target <= 0) return -ESRCH;
    for (uint32_t i = 0; i < MAX_PROCS; i++) {
        struct proc *q = &procs[i];
        if (q->state == P_FREE || q->pid != (uint32_t)target) continue;
        if (q->ppid != p->pid) return -EPERM;        /* own children only */
        if (sig != 0 && q->state != P_ZOMBIE) proc_exit(q, SIGKILL_NR);
        return 0;
    }
    return -ESRCH;
}

int64_t sys_getpid(struct proc *p) {
    return (int64_t)p->pid;
}

/* ---------------------------------------------------------------------------------- */
/* Scheduler                                                                           */
/* ---------------------------------------------------------------------------------- */

#pragma clang section text=""
static void switch_to(uint32_t n) {
    struct proc *q = &procs[n];
    if (fpu_owner != n) {
        if (fpu_owner != K_NONE) ctx_save_fp(procs[fpu_owner].fx);
        ctx_restore_fp(q->fx);
        fpu_owner = n;
    }
    if (cur_slot != n) {
        arch_write_cr3(q->cr3);
        arch_set_user_segs(q->fs_base);
        cur_slot = n;
    }
}

/* Only read, write, readv, writev, wait4 and poll can park a frame. In particular,
 * a completed lseek with offset K_BLOCK never reaches this path. */
static void retry_blocked(struct proc *q) {
    /* A parked service write, iovec or poll may read its own private page.
     * Kernel direct-map copies must not do this under a different user root.
     * Restore the root even if this retry leaves the service parked. */
    int switch_root = q == &procs[ROLE_SERVICE] && cur_slot != ROLE_SERVICE;
    if (switch_root) arch_write_cr3(q->cr3);
    int64_t r = do_syscall(q);
    if (switch_root) arch_write_cr3(cur_slot == K_NONE ? kernel_pml4() : procs[cur_slot].cr3);
    if (q->state == P_BLOCKED && r != K_BLOCK) {
        q->tf.rax = (uint64_t)r;
        q->state = P_RUNNABLE;
    }
}

/* Round-robin after the current slot; parked syscalls are retried in place. */
__attribute__((noinline, section(".text.metal")))
static uint32_t pick_next(void) {
    uint32_t start = (cur_slot == K_NONE) ? 0 : (cur_slot + 1u) % MAX_PROCS;
    for (uint32_t k = 0; k < MAX_PROCS; k++) {
        uint32_t i = (start + k) % MAX_PROCS;
        struct proc *q = &procs[i];
        if (q->state == P_BLOCKED) retry_blocked(q);
        if (q->state == P_RUNNABLE) return i;
    }
    return K_NONE;
}

__attribute__((noinline, section(".text.idle_poll_once")))
uint32_t idle_poll_once(void) {
    return pick_next();
}

/* Nothing runnable: spin (IF = 0, no HLT) until a parked syscall can complete. */
__attribute__((noinline, section(".text.idle_poll_head")))
uint32_t idle_poll_head(void) {
    for (;;) {
        uint32_t n = idle_poll_once();
        if (n != K_NONE) return n;
    }
}

__attribute__((section(".text.schedule_and_load")))
uint64_t schedule_and_load(struct trapframe *tf) {
    uint32_t n = pick_next();
    if (n == K_NONE) n = idle_poll_head();
    switch_to(n);
    struct proc *q = &procs[n];
    tf_copy(tf, &q->tf);
    uint64_t mode = q->resume_iret;
    q->resume_iret = 0;
    return mode;
}

__attribute__((section(".text.sched_first")))
uint64_t sched_first(struct trapframe *tf) {
    return schedule_and_load(tf);
}

__attribute__((section(".text.proc_save_tf")))
void proc_save_tf(struct proc *p, const struct trapframe *tf) {
    tf_copy(&p->tf, tf);
}
