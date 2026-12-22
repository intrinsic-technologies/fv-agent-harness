#ifndef FV_KERNEL_ABI_H
#define FV_KERNEL_ABI_H

#include <stdint.h>

#define API_TOKEN_MAX 1024u

/*
 * Exact 37-entry flat freestanding syscall ABI.
 * Calling convention:
 *   rax = syscall number (0..36)
 *   args = rdi, rsi, rdx, r10, r8, r9
 *   return = rax (negative errno on error)
 *   clobbered = rcx, r11 (per x86-64 SYSCALL)
 */
enum {
    SYS_READ          = 0,
    SYS_WRITE         = 1,
    SYS_READV         = 2,
    SYS_WRITEV        = 3,
    SYS_OPEN          = 4,
    SYS_CLOSE         = 5,
    SYS_LSEEK         = 6,
    SYS_FSTAT         = 7,
    SYS_STAT          = 8,
    SYS_LSTAT         = 9,
    SYS_CHMOD         = 10,
    SYS_GETDENTS64    = 11,
    SYS_MKDIR         = 12,
    SYS_RMDIR         = 13,
    SYS_UNLINK        = 14,
    SYS_RENAME        = 15,
    SYS_CHDIR         = 16,
    SYS_GETCWD        = 17,
    SYS_BRK           = 18,
    SYS_MMAP          = 19,
    SYS_MUNMAP        = 20,
    SYS_ARCH_PRCTL    = 21,
    SYS_FORK          = 22,
    SYS_EXECVE        = 23,
    SYS_WAIT4         = 24,
    SYS_EXIT_GROUP    = 25,
    SYS_KILL          = 26,
    SYS_PIPE2         = 27,
    SYS_DUP2          = 28,
    SYS_FCNTL         = 29,
    SYS_POLL          = 30,
    SYS_GETPID        = 31,
    SYS_CLOCK_GETTIME = 32,
    SYS_GETRANDOM     = 33,
    SYS_NET_TX        = 34,
    SYS_NET_RX        = 35,
    /* Read /secret/api_token into a 1024-byte service buffer. */
    SYS_READ_API_TOKEN = 36,
    SYS_MAX           = 37
};

/* Negative Linux-style errno values returned in rax */
enum {
    EPERM   = 1,
    ENOENT  = 2,
    ESRCH   = 3,
    EIO     = 5,
    ENOEXEC = 8,
    EBADF   = 9,
    ECHILD  = 10,
    EAGAIN  = 11,
    ENOMEM  = 12,
    EACCES  = 13,
    EFAULT  = 14,
    EEXIST  = 17,
    ENOTDIR = 20,
    EISDIR  = 21,
    EINVAL  = 22,
    EMFILE  = 24,
    ENOSPC  = 28,
    ESPIPE  = 29,
    EPIPE   = 32,
    ENOSYS  = 38,
    ENOTEMPTY = 39
};

/* open() flags */
#define O_RDONLY   0x0000
#define O_WRONLY   0x0001
#define O_RDWR     0x0002
#define O_ACCMODE  0x0003
#define O_CREAT    0x0040
#define O_EXCL     0x0080
#define O_TRUNC    0x0200
#define O_APPEND   0x0400
#define O_CLOEXEC  0x80000

/* lseek() whence */
#define SEEK_SET 0
#define SEEK_CUR 1
#define SEEK_END 2

/* fcntl() commands */
#define F_DUPFD         0
#define F_GETFD         1
#define F_SETFD         2
#define F_DUPFD_CLOEXEC 1030
#define FD_CLOEXEC      1

/* arch_prctl() */
#define ARCH_SET_FS     0x1002

/* poll() */
#define POLLIN   0x0001
#define POLLOUT  0x0004
#define POLLERR  0x0008
#define POLLHUP  0x0010

/* clock_gettime() */
#define CLOCK_REALTIME  0
#define CLOCK_MONOTONIC 1

/* Fixed kernel bounds */
#define MAX_PROCS     16
#define MAX_FDS       32
#define MAX_PIPES     16
#define MAX_INODES    256
#define PIPE_BUF_SIZE 4096
#define MAX_IO_CHUNK  4096
#define MAX_PATH_LEN  256
#define MAX_FRAME_LEN 1514
#define MIN_FRAME_LEN 54

/* Each pair below denotes one process's own read and write ends. */
enum { ROLE_SERVICE = 0, ROLE_TOOLS = 1, ROLE_CORE = 2, FIRST_CHILD_SLOT = 3 };
enum { ROLE_SERVICE_REQUEST = 0, ROLE_SERVICE_REPLY = 1 };
enum { ROLE_TOOLS_COMMAND = 0, ROLE_TOOLS_RESULT = 1 };
enum { ROLE_CORE_REPLY = 0, ROLE_CORE_REQUEST = 1, ROLE_CORE_RESULT = 2, ROLE_CORE_COMMAND = 3 };
#define ROLE_CORE_UID 3u

struct k_iovec {
    uint64_t iov_base;
    uint64_t iov_len;
};

struct k_stat {
    uint64_t st_dev;
    uint64_t st_ino;
    uint32_t st_mode;
    uint32_t st_uid;
    uint64_t st_size;
};

struct k_pollfd {
    int32_t  fd;
    int16_t  events;
    int16_t  revents;
};

struct k_timespec {
    uint64_t tv_sec;
    uint64_t tv_nsec;
};

struct k_dirent64 {
    uint64_t d_ino;
    uint16_t d_reclen;
    uint8_t  d_type;
    char     d_name[61];
};

#define DT_REG 8
#define DT_DIR 4

#define S_IFMT   0170000u
#define S_IFREG  0100000u
#define S_IFDIR  0040000u

/* User virtual address base (identical across all slots; mapped to disjoint physical slices) */
#define USER_VA_BASE   0x0000000100000000ULL
#define USER_STACK_TOP 0x0000000103FF0000ULL

#endif /* FV_KERNEL_ABI_H */
