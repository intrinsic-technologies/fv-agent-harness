/*
 * file.c: per-process fd tables, shared open-file descriptions, bounded pipes, fd I/O.
 *
 *  - FD_KERNEL_CLOEXEC is immutable under F_SETFD and propagated by dup2 / F_DUPFD /
 *    F_DUPFD_CLOEXEC; any fd carrying it is closed on a successful execve.
 *  - Every transfer is capped at MAX_IO_CHUNK and staged through the kernel bounce buffer.
 *  - Pipe reads/writes that cannot make progress return K_BLOCK (park + retry); a pipe
 *    write of len <= PIPE_BUF is atomic.
 */
#include "kernel.h"

#define POLLNVAL 0x0020
#define IOV_MAX_K 16

struct ofile ofiles[MAX_OFILES];
struct pipe pipes[MAX_PIPES];

__attribute__((section(".text.fd")))
int64_t fd_lookup(const struct proc *p, uint64_t fd, struct ofile **of) {
    if (fd >= MAX_FDS) return -EBADF;
    uint32_t o = p->fds[fd].of;
    if (o == 0 || o > MAX_OFILES) return -EBADF;
    *of = &ofiles[o - 1u];
    return 0;
}

__attribute__((section(".text.fd")))
int64_t fd_alloc_slot(const struct proc *p, uint32_t lowest) {
    for (uint32_t i = lowest; i < MAX_FDS; i++) {
        if (p->fds[i].of == 0) return (int64_t)i;
    }
    return -EMFILE;
}

__attribute__((section(".text.fd")))
int64_t ofile_alloc(uint32_t kind, uint32_t obj, uint32_t oflags) {
    for (uint32_t i = 0; i < MAX_OFILES; i++) {
        struct ofile *o = &ofiles[i];
        if (o->refs != 0) continue;
        o->refs = 1;
        o->kind = kind;
        o->obj = obj;
        o->oflags = oflags;
        o->off = 0;
        if (kind == OF_FILE || kind == OF_DIR) inodes[obj].open_refs++;
        return (int64_t)i;
    }
    return -EMFILE;
}

static uint32_t ofile_free_count(void) {
    uint32_t n = 0;
    for (uint32_t i = 0; i < MAX_OFILES; i++) {
        if (ofiles[i].refs == 0) n++;
    }
    return n;
}

static void pipe_maybe_free(uint32_t idx) {
    struct pipe *pp = &pipes[idx];
    if (pp->readers == 0 && pp->writers == 0) {
        pp->used = 0;
        pp->head = 0;
        pp->count = 0;
    }
}

__attribute__((section(".text.fd")))
void ofile_put(uint32_t idx) {
    struct ofile *o = &ofiles[idx];
    if (o->refs == 0) return;
    o->refs--;
    if (o->refs != 0) return;
    if (o->kind == OF_FILE || o->kind == OF_DIR) {
        inodes[o->obj].open_refs--;
        ramfs_inode_put(o->obj);
    } else if (o->kind == OF_PIPE_R) {
        pipes[o->obj].readers--;
        pipe_maybe_free(o->obj);
    } else if (o->kind == OF_PIPE_W) {
        pipes[o->obj].writers--;
        pipe_maybe_free(o->obj);
    }
    o->kind = OF_FREE;
}

static void fd_close_slot(struct proc *p, uint32_t fd) {
    uint32_t o = p->fds[fd].of;
    p->fds[fd].of = 0;
    p->fds[fd].flags = 0;
    if (o != 0) ofile_put(o - 1u);
}

__attribute__((section(".text.fd")))
void fd_close_all(struct proc *p) {
    for (uint32_t i = 0; i < MAX_FDS; i++) fd_close_slot(p, i);
}

__attribute__((section(".text.fd")))
void fd_close_on_exec(struct proc *p) {
    for (uint32_t i = 0; i < MAX_FDS; i++) {
        if ((p->fds[i].flags & (FDF_CLOEXEC | FDF_KERNEL_CLOEXEC)) != 0) fd_close_slot(p, i);
    }
}

__attribute__((section(".text.metal")))
void fd_fork_copy(struct proc *child, const struct proc *parent) {
    for (uint32_t i = 0; i < MAX_FDS; i++) {
        /* Check every alias before taking a reference. */
        if (parent->fds[i].flags & FDF_KERNEL_CLOEXEC) {
            child->fds[i] = (struct fdent){0};
            continue;
        }
        child->fds[i] = parent->fds[i];
        if (parent->fds[i].of != 0) ofiles[parent->fds[i].of - 1u].refs++;
    }
}

int64_t pipe_create(uint32_t *rd_of, uint32_t *wr_of) {
    if (ofile_free_count() < 2) return -EMFILE;
    for (uint32_t i = 0; i < MAX_PIPES; i++) {
        struct pipe *pp = &pipes[i];
        if (pp->used) continue;
        pp->used = 1;
        pp->readers = 1;
        pp->writers = 1;
        pp->head = 0;
        pp->count = 0;
        *rd_of = (uint32_t)ofile_alloc(OF_PIPE_R, i, O_RDONLY);
        *wr_of = (uint32_t)ofile_alloc(OF_PIPE_W, i, O_WRONLY);
        return 0;
    }
    return -EMFILE;
}

/* ---------------------------------------------------------------------------------- */

static int64_t pipe_read(struct proc *p, struct pipe *pp, uint64_t ubuf, uint64_t len) {
    if (len == 0) return 0;
    if (pp->count == 0) return pp->writers == 0 ? 0 : K_BLOCK;
    uint64_t n = len < pp->count ? len : pp->count;
    if (uaccess_ok(p, ubuf, n, 1) != 0) return -EFAULT;
    for (uint64_t i = 0; i < n; i++) kbuf[i] = pp->buf[(pp->head + i) % PIPE_BUF_SIZE];
    if (copy_to_user(p, ubuf, kbuf, n) != 0) return -EFAULT;
    pp->head = (uint32_t)((pp->head + n) % PIPE_BUF_SIZE);
    pp->count -= (uint32_t)n;
    return (int64_t)n;
}

static int64_t pipe_write(struct proc *p, struct pipe *pp, uint64_t ubuf, uint64_t len) {
    if (pp->readers == 0) return -EPIPE;
    if (len == 0) return 0;
    if (PIPE_BUF_SIZE - pp->count < len) return K_BLOCK;   /* len <= PIPE_BUF: atomic */
    if (copy_from_user(p, kbuf, ubuf, len) != 0) return -EFAULT;
    uint32_t tail = (pp->head + pp->count) % PIPE_BUF_SIZE;
    for (uint64_t i = 0; i < len; i++) pp->buf[(tail + i) % PIPE_BUF_SIZE] = kbuf[i];
    pp->count += (uint32_t)len;
    return (int64_t)len;
}

int64_t sys_read(struct proc *p, uint64_t fd, uint64_t ubuf, uint64_t len) {
    struct ofile *of;
    int64_t r = fd_lookup(p, fd, &of);
    if (r != 0) return r;
    if (len > MAX_IO_CHUNK) len = MAX_IO_CHUNK;
    if (of->kind == OF_PIPE_R) return pipe_read(p, &pipes[of->obj], ubuf, len);
    if (of->kind == OF_DIR) return -EISDIR;
    if (of->kind != OF_FILE || (of->oflags & O_ACCMODE) == O_WRONLY) return -EBADF;
    if (uaccess_ok(p, ubuf, len, 1) != 0) return -EFAULT;
    int64_t n = ramfs_read_kernel(of->obj, of->off, kbuf, len);
    if (copy_to_user(p, ubuf, kbuf, (uint64_t)n) != 0) return -EFAULT;
    of->off += (uint64_t)n;
    return n;
}

int64_t sys_write(struct proc *p, uint64_t fd, uint64_t ubuf, uint64_t len) {
    struct ofile *of;
    int64_t r = fd_lookup(p, fd, &of);
    if (r != 0) return r;
    if (len > MAX_IO_CHUNK) len = MAX_IO_CHUNK;
    if (of->kind == OF_PIPE_W) return pipe_write(p, &pipes[of->obj], ubuf, len);
    if (of->kind != OF_FILE || (of->oflags & O_ACCMODE) == O_RDONLY) return -EBADF;
    if (copy_from_user(p, kbuf, ubuf, len) != 0) return -EFAULT;
    if ((of->oflags & O_APPEND) != 0) of->off = inodes[of->obj].size;
    int64_t n = ramfs_write_kernel(of->obj, of->off, kbuf, len);
    if (n > 0) of->off += (uint64_t)n;
    return n;
}

static int64_t sys_rwv(struct proc *p, uint64_t fd, uint64_t uiov, uint64_t cnt, int write) {
    struct k_iovec iov[IOV_MAX_K];
    if (cnt > IOV_MAX_K) return -EINVAL;
    if (copy_from_user(p, iov, uiov, cnt * sizeof(struct k_iovec)) != 0) return -EFAULT;
    int64_t total = 0;
    for (uint64_t i = 0; i < cnt; i++) {
        int64_t r = write ? sys_write(p, fd, iov[i].iov_base, iov[i].iov_len)
                          : sys_read(p, fd, iov[i].iov_base, iov[i].iov_len);
        if (r == K_BLOCK || r < 0) return total != 0 ? total : r;
        total += r;
        if ((uint64_t)r < iov[i].iov_len) break;
    }
    return total;
}

int64_t sys_readv(struct proc *p, uint64_t fd, uint64_t uiov, uint64_t cnt) {
    return sys_rwv(p, fd, uiov, cnt, 0);
}

int64_t sys_writev(struct proc *p, uint64_t fd, uint64_t uiov, uint64_t cnt) {
    return sys_rwv(p, fd, uiov, cnt, 1);
}

int64_t sys_close(struct proc *p, uint64_t fd) {
    struct ofile *of;
    int64_t r = fd_lookup(p, fd, &of);
    if (r != 0) return r;
    fd_close_slot(p, (uint32_t)fd);
    return 0;
}

int64_t sys_lseek(struct proc *p, uint64_t fd, uint64_t off, uint64_t whence) {
    struct ofile *of;
    int64_t r = fd_lookup(p, fd, &of);
    if (r != 0) return r;
    if (of->kind == OF_DIR) {
        if (whence != SEEK_SET || off != 0) return -EINVAL;
        of->off = 0;
        return 0;
    }
    if (of->kind != OF_FILE) return -ESPIPE;
    int64_t base;
    if (whence == SEEK_SET) base = 0;
    else if (whence == SEEK_CUR) base = (int64_t)of->off;
    else if (whence == SEEK_END) base = (int64_t)inodes[of->obj].size;
    else return -EINVAL;
    int64_t delta = (int64_t)off;
    if ((delta > 0 && base > INT64_MAX - delta) || base + delta < 0) return -EINVAL;
    of->off = (uint64_t)(base + delta);
    return (int64_t)of->off;
}

int64_t sys_fstat(struct proc *p, uint64_t fd, uint64_t ustat) {
    struct ofile *of;
    int64_t r = fd_lookup(p, fd, &of);
    if (r != 0) return r;
    struct k_stat st;
    memset(&st, 0, sizeof(st));
    if (of->kind == OF_FILE || of->kind == OF_DIR) {
        fill_stat_inode(&st, of->obj);
    } else {
        st.st_dev = 1;
        st.st_mode = S_IFIFO | 0600u;
        st.st_uid = p->uid;
    }
    return copy_to_user(p, ustat, &st, sizeof(st));
}

int64_t sys_pipe2(struct proc *p, uint64_t ufds, uint64_t flags) {
    if ((flags & ~(uint64_t)O_CLOEXEC) != 0) return -EINVAL;
    if (uaccess_ok(p, ufds, 8, 1) != 0) return -EFAULT;
    int64_t a = fd_alloc_slot(p, 0);
    if (a < 0) return a;
    int64_t b = fd_alloc_slot(p, (uint32_t)a + 1u);
    if (b < 0) return b;
    uint32_t rd, wr;
    int64_t r = pipe_create(&rd, &wr);
    if (r != 0) return r;
    uint8_t fl = (flags & O_CLOEXEC) ? FDF_CLOEXEC : 0;
    p->fds[a].of = (uint16_t)(rd + 1u);
    p->fds[a].flags = fl;
    p->fds[b].of = (uint16_t)(wr + 1u);
    p->fds[b].flags = fl;
    int32_t out[2] = {(int32_t)a, (int32_t)b};
    return copy_to_user(p, ufds, out, sizeof(out));
}

static void fd_dup_into(struct proc *p, uint32_t oldfd, uint32_t newfd, uint8_t extra) {
    uint32_t o = p->fds[oldfd].of;
    uint8_t kflag = p->fds[oldfd].flags & FDF_KERNEL_CLOEXEC;
    ofiles[o - 1u].refs++;
    if (p->fds[newfd].of != 0) fd_close_slot(p, newfd);
    p->fds[newfd].of = (uint16_t)o;
    p->fds[newfd].flags = (uint8_t)(kflag | extra);
}

int64_t sys_dup2(struct proc *p, uint64_t oldfd, uint64_t newfd) {
    struct ofile *of;
    int64_t r = fd_lookup(p, oldfd, &of);
    if (r != 0) return r;
    if (newfd >= MAX_FDS) return -EBADF;
    if (oldfd == newfd) return (int64_t)newfd;
    fd_dup_into(p, (uint32_t)oldfd, (uint32_t)newfd, 0);
    return (int64_t)newfd;
}

int64_t sys_fcntl(struct proc *p, uint64_t fd, uint64_t cmd, uint64_t arg) {
    struct ofile *of;
    int64_t r = fd_lookup(p, fd, &of);
    if (r != 0) return r;
    if (cmd == F_DUPFD || cmd == F_DUPFD_CLOEXEC) {
        if (arg >= MAX_FDS) return -EINVAL;
        int64_t nfd = fd_alloc_slot(p, (uint32_t)arg);
        if (nfd < 0) return nfd;
        fd_dup_into(p, (uint32_t)fd, (uint32_t)nfd, cmd == F_DUPFD_CLOEXEC ? FDF_CLOEXEC : 0);
        return nfd;
    }
    if (cmd == F_GETFD) {
        return (p->fds[fd].flags & (FDF_CLOEXEC | FDF_KERNEL_CLOEXEC)) ? FD_CLOEXEC : 0;
    }
    if (cmd == F_SETFD) {
        uint8_t keep = p->fds[fd].flags & FDF_KERNEL_CLOEXEC;   /* immutable */
        p->fds[fd].flags = (uint8_t)(keep | ((arg & FD_CLOEXEC) ? FDF_CLOEXEC : 0));
        return 0;
    }
    return -EINVAL;
}

static uint32_t poll_one(const struct proc *p, int32_t fd, uint32_t events) {
    uint32_t r = 0;
    if (fd < 0) return 0;
    if (fd == POLL_FD_NET) {
        if (p != &procs[ROLE_SERVICE] || !p->can_net) return POLLNVAL;
        if (nic_rx_ready()) r |= POLLIN;
        if (nic_tx_space()) r |= POLLOUT;
        return r & events;
    }
    struct ofile *of;
    if (fd_lookup(p, (uint64_t)fd, &of) != 0) return POLLNVAL;
    if (of->kind == OF_PIPE_R) {
        const struct pipe *pp = &pipes[of->obj];
        if (pp->count != 0) r |= POLLIN;
        if (pp->writers == 0) r |= POLLHUP;
    } else if (of->kind == OF_PIPE_W) {
        const struct pipe *pp = &pipes[of->obj];
        if (pp->readers == 0) r |= POLLERR;
        else if (pp->count < PIPE_BUF_SIZE) r |= POLLOUT;
    } else {
        r |= POLLIN | POLLOUT;
    }
    return r & (events | POLLERR | POLLHUP);
}

__attribute__((section(".text.metal")))
int64_t sys_poll(struct proc *p, uint64_t ufds, uint64_t nfds, uint64_t timeout_ms) {
    struct k_pollfd pf[MAX_FDS];
    if (nfds > MAX_FDS) return -EINVAL;
    if (copy_from_user(p, pf, ufds, nfds * sizeof(struct k_pollfd)) != 0) return -EFAULT;
    int32_t tmo = (int32_t)timeout_ms;
    if (p->state != P_BLOCKED) {     /* first attempt: fix the deadline */
        p->poll_deadline = tmo < 0 ? UINT64_MAX
                                   : clock_now_ns() + (uint64_t)tmo * 1000000ULL;
    }
    int64_t ready = 0;
    for (uint64_t i = 0; i < nfds; i++) {
        uint32_t rev = poll_one(p, pf[i].fd, (uint16_t)pf[i].events);
        pf[i].revents = (int16_t)rev;
        if (rev != 0) ready++;
    }
    if (ready == 0 && tmo != 0 && clock_now_ns() < p->poll_deadline) return K_BLOCK;
    if (copy_to_user(p, ufds, pf, nfds * sizeof(struct k_pollfd)) != 0) return -EFAULT;
    return ready;
}
