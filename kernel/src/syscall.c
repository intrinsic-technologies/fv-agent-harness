/*
 * syscall.c: the flat 37-entry syscall ABI (0..36) dispatched through an explicit binary
 * if/else tree (no switch, no jump table, no function pointers), plus the ring-0 entry
 * points called from trap.S: syscall_dispatch, fault_dispatch, trap_bad_resume.
 */
#include "kernel.h"

#define SIGTRAP_NR 5
#define SIGILL_NR  4
#define SIGFPE_NR  8
#define SIGBUS_NR  7
#define SIGSEGV_NR 11

/* K_BLOCK also denotes a completed seek. Review this split together with
 * do_syscall, the retry loop, and the Lean system call model on every ABI extension. */
_Static_assert(SYS_MAX == 37 && SYS_READ_API_TOKEN == 36 && SYS_LSEEK == 6, "review the syscall result domain");
_Static_assert(SYS_READ == 0 && SYS_WRITE == 1 && SYS_READV == 2 && SYS_WRITEV == 3 &&
               SYS_WAIT4 == 24 && SYS_POLL == 30, "review the six retryable syscalls");

int64_t service_input(struct proc *p, uint64_t dst, uint64_t size);

/* Arguments: rdi, rsi, rdx, r10, r8, r9 of the saved user frame; number in rax. */
__attribute__((section(".text.metal")))
int64_t do_syscall(struct proc *p) {
    const struct trapframe *t = &p->tf;
    uint64_t nr = t->rax;
    uint64_t a0 = t->rdi, a1 = t->rsi, a2 = t->rdx, a3 = t->r10, a4 = t->r8;
    if (nr >= SYS_MAX) return -ENOSYS;
    if (nr < 18) {
        if (nr < 9) {
            if (nr < 4) {
                if (nr < 2) {
                    if (nr == SYS_READ) return sys_read(p, a0, a1, a2);
                    return sys_write(p, a0, a1, a2);
                }
                if (nr == SYS_READV) return sys_readv(p, a0, a1, a2);
                return sys_writev(p, a0, a1, a2);
            }
            if (nr < 6) {
                if (nr == SYS_OPEN) return sys_open(p, a0, a1, a2);
                return sys_close(p, a0);
            }
            if (nr == SYS_LSEEK) return sys_lseek(p, a0, a1, a2);
            if (nr == SYS_FSTAT) return sys_fstat(p, a0, a1);
            return sys_stat(p, a0, a1);
        }
        if (nr < 13) {
            if (nr < 11) {
                if (nr == SYS_LSTAT) return sys_stat(p, a0, a1);   /* no symlinks */
                return sys_chmod(p, a0, a1);
            }
            if (nr == SYS_GETDENTS64) return sys_getdents64(p, a0, a1, a2);
            return sys_mkdir(p, a0, a1);
        }
        if (nr < 15) {
            if (nr == SYS_RMDIR) return sys_rmdir(p, a0);
            return sys_unlink(p, a0);
        }
        if (nr == SYS_RENAME) return sys_rename(p, a0, a1);
        if (nr == SYS_CHDIR) return sys_chdir(p, a0);
        return sys_getcwd(p, a0, a1);
    }
    if (nr < 27) {
        if (nr < 22) {
            if (nr < 20) {
                if (nr == SYS_BRK) return sys_brk(p, a0);
                return sys_mmap(p, a0, a1, a2, a3, a4);
            }
            if (nr == SYS_MUNMAP) return sys_munmap(p, a0, a1);
            return sys_arch_prctl(p, a0, a1);
        }
        if (nr < 24) {
            if (nr == SYS_FORK) return sys_fork(p);
            return sys_execve(p, a0, a1, a2);
        }
        if (nr == SYS_WAIT4) return sys_wait4(p, a0, a1, a2);
        if (nr == SYS_EXIT_GROUP) return sys_exit_group(p, a0);
        return sys_kill(p, a0, a1);
    }
    if (nr < 31) {
        if (nr < 29) {
            if (nr == SYS_PIPE2) return sys_pipe2(p, a0, a1);
            return sys_dup2(p, a0, a1);
        }
        if (nr == SYS_FCNTL) return sys_fcntl(p, a0, a1, a2);
        return sys_poll(p, a0, a1, a2);
    }
    if (nr < 33) {
        if (nr == SYS_GETPID) return sys_getpid(p);
        return sys_clock_gettime(p, a0, a1);
    }
    if (nr == SYS_GETRANDOM) return sys_getrandom(p, a0, a1, a2);
    /* No service-only I/O on a retry. The scheduler can retry a parked frame under
     * another process's CR3. Check the saved caller as well as the live slot. */
    if (p != &procs[ROLE_SERVICE] || cur_slot != ROLE_SERVICE ||
        p->state != P_RUNNABLE || !p->can_net) return -EPERM;
    if (nr == SYS_NET_TX) return sys_net_tx(p, a0, a1);
    return service_input(p, a0, a1);
}

/* Keep the call displacement in syscall_dispatch stable while the implementation
 * lives with the other metal hooks. A retry calls do_syscall directly. */
extern int64_t dispatch_target(struct proc *);
__asm__(".pushsection .text.dispatch_target, \"ax\"\n"
        ".globl dispatch_target\n.type dispatch_target,@function\n"
        "dispatch_target: jmp do_syscall\n"
        ".size dispatch_target, .-dispatch_target\n.popsection");

/* Only slot 0 may read /secret/api_token. This operation never blocks.
 * Its immutable first block is block zero of the ramfs data pool. No path,
 * file descriptor, or shared bounce buffer is involved. */
__attribute__((section(".text.dispatch_target"), noinline))
int64_t service_input(struct proc *p, uint64_t dst, uint64_t size) {
    if (p->tf.rax == SYS_NET_RX) return sys_net_rx(p, dst, size);
    const struct inode *file = &inodes[INO_API_TOKEN];
    if (file->id != 3 || file->size == 0) return -ENOENT;
    if (file->size > API_TOKEN_MAX || file->blk[0] != 1) return -EINVAL;
    const uint8_t *source = kva(boot_layout.ramfs_phys_base);
    int64_t result = copy_to_user(p, dst, source, file->size);
    return result ? result : (int64_t)file->size;
}

/* SYSCALL entry from trap.S. Returns the resume mode for trap_exit (0 SYSRETQ, 1 IRETQ). */
uint64_t syscall_dispatch(struct trapframe *tf) {
    if (cur_slot == K_NONE) kernel_panic();
    struct proc *p = &procs[cur_slot];
    proc_save_tf(p, tf);
    int64_t r = dispatch_target(p);
    if (p->state == P_RUNNABLE) {
        /* lseek never waits. Its full nonnegative offset range includes the
         * internal wait marker. Read the saved number before writing the result. */
        if (r == K_BLOCK && p->tf.rax != SYS_LSEEK) p->state = P_BLOCKED;
        else p->tf.rax = (uint64_t)r;
    }
    return schedule_and_load(tf);
}

static int32_t signal_for_vector(uint64_t v) {
    if (v == 1 || v == 3) return SIGTRAP_NR;
    if (v == 6) return SIGILL_NR;
    if (v == 0 || v == 16 || v == 19) return SIGFPE_NR;
    if (v == 17) return SIGBUS_NR;
    return SIGSEGV_NR;
}

/* Ring-3 exception (vectors 0..31, #DB via IST1): terminate the caller, reschedule. */
uint64_t fault_dispatch(struct trapframe *tf) {
    if (cur_slot == K_NONE) kernel_panic();
    struct proc *p = &procs[cur_slot];
    proc_exit(p, signal_for_vector(tf->vector));
    return schedule_and_load(tf);
}

/* A resume frame failed trap.S validation (only if kernel state is inconsistent). */
uint64_t trap_bad_resume(struct trapframe *tf) {
    if (cur_slot == K_NONE) kernel_panic();
    proc_exit(&procs[cur_slot], SIGSEGV_NR);
    return schedule_and_load(tf);
}
