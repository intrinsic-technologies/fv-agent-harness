#ifndef METAL_SYS_H
#define METAL_SYS_H

#include "abi.h"
#include <stddef.h>

/* SYSCALL preserves all input argument registers except architectural RCX/R11.
 * The memory clobber covers both copyin and copyout through pointer arguments. */
#define KSYSCALL(...) __asm__ volatile ("syscall" : "+a"(n) : __VA_ARGS__ : "rcx", "r11", "cc", "memory")
static inline long syscall0(long n) {
    __asm__ volatile ("syscall" : "+a"(n) : : "rcx", "r11", "cc", "memory");
    return n;
}
static inline long syscall1(long n, long a) {
    KSYSCALL("D"(a));
    return n;
}
/* Keep the syscall number a parameter. Our proof tooling reads an immediate 15
 * before SYSCALL as Linux sigreturn, but here SYS_RENAME (15) returns. */
__attribute__((noinline)) static long syscall2(long n, long a, long b) {
    KSYSCALL("D"(a), "S"(b));
    return n;
}
static inline long syscall3(long n, long a, long b, long c) {
    KSYSCALL("D"(a), "S"(b), "d"(c));
    return n;
}
static inline long syscall4(long n, long a, long b, long c, long d) {
    register long arg4 __asm__("r10") = d;
    KSYSCALL("D"(a), "S"(b), "d"(c), "r"(arg4));
    return n;
}
static inline long syscall5(long n, long a, long b, long c, long d, long e) {
    register long arg4 __asm__("r10") = d;
    register long arg5 __asm__("r8") = e;
    KSYSCALL("D"(a), "S"(b), "d"(c), "r"(arg4), "r"(arg5));
    return n;
}
static inline long syscall6(long n, long a, long b, long c, long d, long e, long f) {
    register long arg4 __asm__("r10") = d;
    register long arg5 __asm__("r8") = e;
    register long arg6 __asm__("r9") = f;
    KSYSCALL("D"(a), "S"(b), "d"(c), "r"(arg4), "r"(arg5), "r"(arg6));
    return n;
}
#undef KSYSCALL

static inline long k_read(long fd, void *buf, size_t size) { return syscall3(SYS_READ, fd, (long)buf, size); }
static inline long k_write(long fd, const void *buf, size_t size) { return syscall3(SYS_WRITE, fd, (long)buf, size); }
static inline long k_readv(long fd, const struct k_iovec *v, long cnt) { return syscall3(SYS_READV, fd, (long)v, cnt); }
static inline long k_writev(long fd, const struct k_iovec *v, long cnt) { return syscall3(SYS_WRITEV, fd, (long)v, cnt); }
static inline long k_open(const char *path, long flags, long mode) { return syscall3(SYS_OPEN, (long)path, flags, mode); }
static inline long k_close(long fd) { return syscall1(SYS_CLOSE, fd); }
static inline long k_lseek(long fd, long off, long whence) { return syscall3(SYS_LSEEK, fd, off, whence); }
static inline long k_fstat(long fd, struct k_stat *st) { return syscall2(SYS_FSTAT, fd, (long)st); }
static inline long k_stat(const char *path, struct k_stat *st) { return syscall2(SYS_STAT, (long)path, (long)st); }
static inline long k_lstat(const char *path, struct k_stat *st) { return syscall2(SYS_LSTAT, (long)path, (long)st); }
static inline long k_chmod(const char *path, long mode) { return syscall2(SYS_CHMOD, (long)path, mode); }
static inline long k_getdents64(long fd, void *buf, size_t size) { return syscall3(SYS_GETDENTS64, fd, (long)buf, size); }
static inline long k_mkdir(const char *path, long mode) { return syscall2(SYS_MKDIR, (long)path, mode); }
static inline long k_rmdir(const char *path) { return syscall1(SYS_RMDIR, (long)path); }
static inline long k_unlink(const char *path) { return syscall1(SYS_UNLINK, (long)path); }
static inline long k_rename(const char *old, const char *newpath) { return syscall2(SYS_RENAME, (long)old, (long)newpath); }
static inline long k_chdir(const char *path) { return syscall1(SYS_CHDIR, (long)path); }
static inline long k_getcwd(char *buf, size_t size) { return syscall2(SYS_GETCWD, (long)buf, size); }
static inline long k_brk(void *addr) { return syscall1(SYS_BRK, (long)addr); }
static inline long k_mmap(void *addr, size_t len, long prot, long flags, long fd, long off) {
    return syscall6(SYS_MMAP, (long)addr, len, prot, flags, fd, off);
}
static inline long k_munmap(void *addr, size_t len) { return syscall2(SYS_MUNMAP, (long)addr, len); }
static inline long k_arch_prctl(long code, void *addr) { return syscall2(SYS_ARCH_PRCTL, code, (long)addr); }
static inline long k_fork(void) { return syscall0(SYS_FORK); }
static inline long k_execve(const char *path, char *const argv[], char *const envp[]) {
    return syscall3(SYS_EXECVE, (long)path, (long)argv, (long)envp);
}
static inline long k_wait4(long pid, int *status, long opts, void *usage) { return syscall4(SYS_WAIT4, pid, (long)status, opts, (long)usage); }
__attribute__((noreturn)) static inline void k_exit_group(long status) {
    syscall1(SYS_EXIT_GROUP, status);
    __builtin_trap();
}
static inline long k_kill(long pid, long sig) { return syscall2(SYS_KILL, pid, sig); }
static inline long k_pipe2(int fds[2], long flags) { return syscall2(SYS_PIPE2, (long)fds, flags); }
static inline long k_dup2(long old, long newfd) { return syscall2(SYS_DUP2, old, newfd); }
static inline long k_fcntl(long fd, long cmd, long arg) { return syscall3(SYS_FCNTL, fd, cmd, arg); }
static inline long k_poll(struct k_pollfd *fds, size_t cnt, long timeout) { return syscall3(SYS_POLL, (long)fds, cnt, timeout); }
static inline long k_getpid(void) { return syscall0(SYS_GETPID); }
static inline long k_clock_gettime(long clock, struct k_timespec *ts) { return syscall2(SYS_CLOCK_GETTIME, clock, (long)ts); }
static inline long k_getrandom(void *buf, size_t size, long flags) { return syscall3(SYS_GETRANDOM, (long)buf, size, flags); }
static inline long k_net_tx(const void *frame, size_t size) { return syscall2(SYS_NET_TX, (long)frame, size); }
static inline long k_net_rx(void *frame, size_t size) { return syscall2(SYS_NET_RX, (long)frame, size); }

#endif
