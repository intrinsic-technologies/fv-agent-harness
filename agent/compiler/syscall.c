/* Compiled inside musl. SYS_lowercase names come from musl's x86-64
 * syscall table. The guest wrappers and errno values come from fv_sys.h.
 * Return raw negative errors here and leave errno handling to musl. */
#include "fv_sys.h"
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include "kstat.h"

/* src/stat/fstatat.c expects the x86-64 kernel layout, even for stat()
 * and fstat(). The guest supplies no timestamps or group information. */
static long guest_stat(long nr, long arg, struct kstat *out)
{
    struct k_stat st;
    if (!out) return -EFAULT;
    long ret = syscall2(nr, arg, (long)&st);
    if (ret < 0) return ret;
    *out = (struct kstat){
        .st_dev = st.st_dev,
        .st_ino = st.st_ino,
        .st_nlink = 1,
        .st_mode = st.st_mode,
        .st_uid = st.st_uid,
        .st_size = st.st_size,
        .st_blksize = MAX_IO_CHUNK,
        .st_blocks = (st.st_size + 511) / 512,
    };
    return 0;
}

hidden long __fv_syscall(long n, long a, long b, long c, long d, long e, long f)
{
    switch (n) {
    case SYS_read:   return k_read(a, (void *)b, c);
    case SYS_write:  return k_write(a, (const void *)b, c);
    case SYS_readv:  return k_readv(a, (const struct k_iovec *)b, c);
    case SYS_writev: return k_writev(a, (const struct k_iovec *)b, c);
    case SYS_open:   return k_open((const char *)a, b, c);
    case SYS_close:  return k_close(a);
    case SYS_lseek:  return k_lseek(a, b, c);
    case SYS_fstat:  return guest_stat(SYS_FSTAT, a, (struct kstat *)b);
    case SYS_stat:   return guest_stat(SYS_STAT, a, (struct kstat *)b);
    case SYS_lstat:  return guest_stat(SYS_LSTAT, a, (struct kstat *)b);
    case SYS_readlink: {
        /* realpath() probes each component. RAMFS has no symlinks.
         * Report a non-link only if the lookup actually succeeded. */
        struct k_stat st;
        long ret = k_lstat((const char *)a, &st);
        return ret < 0 ? ret : -EINVAL;
    }
    case SYS_chmod:  return k_chmod((const char *)a, b);
    case SYS_mkdir:  return k_mkdir((const char *)a, b);
    case SYS_rmdir:  return k_rmdir((const char *)a);
    case SYS_unlink: return k_unlink((const char *)a);
    case SYS_rename: return k_rename((const char *)a, (const char *)b);
    case SYS_chdir:  return k_chdir((const char *)a);
    case SYS_getcwd: return k_getcwd((char *)a, b);
    case SYS_brk:    return k_brk((void *)a);
    case SYS_mmap:
        if (!(d & MAP_ANONYMOUS) || (d & MAP_TYPE) != MAP_PRIVATE || f)
            return -ENOSYS;
        return k_mmap((void *)a, b, c, d, e, f);
    case SYS_munmap:     return k_munmap((void *)a, b);
    case SYS_arch_prctl: return k_arch_prctl(a, (void *)b);
    case SYS_fork:       return k_fork();
    case SYS_execve:     return k_execve((const char *)a, (char **)b, (char **)c);
    case SYS_wait4:
        if (d) return -ENOSYS;  /* No resource accounting. */
        return k_wait4(a, (int *)b, c, 0);
    case SYS_exit:
    case SYS_exit_group: k_exit_group(a);
    case SYS_kill:       return k_kill(a, b);
    case SYS_pipe:       return k_pipe2((int *)a, 0);
    case SYS_pipe2:      return k_pipe2((int *)a, b);
    case SYS_dup:        return k_fcntl(a, F_DUPFD, 0);
    case SYS_dup2:       return k_dup2(a, b);
    case SYS_fcntl:      return k_fcntl(a, b, c);
    case SYS_poll:       return k_poll((struct k_pollfd *)a, b, c);
    /* __init_tp needs the main thread ID. With a single thread there is
     * no other thread to observe a clear_child_tid store on exit. */
    case SYS_set_tid_address:
    case SYS_gettid:
    case SYS_getpid:        return k_getpid();
    case SYS_clock_gettime: return k_clock_gettime(a, (struct k_timespec *)b);
    case SYS_getrandom:     return k_getrandom((void *)a, b, c);
    default:                return -ENOSYS;
    }
}
