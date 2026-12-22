/* Shared guest operations. Callers own framing and argument validation.
 * path_a, path_b and Rp refer only to the current synchronous command. */
#ifndef FV_TOOLS_EFFECTS_H
#define FV_TOOLS_EFFECTS_H

#include "p2_files.h"
#include "../common/proto.h"
#include "../lib/sys.h"
#include "../lib/ulib.h"

static char reply[PROTO_MAX_REPLY + 1];
static struct buf Rp = BUF_INIT(reply);
static char path_a[300], path_b[300];
static uint8_t io[8192];

static void err_call(const char *call, const char *path, long rc) {
    buf_str(&Rp, call);
    buf_str(&Rp, "(\"");
    buf_str(&Rp, path);
    buf_str(&Rp, "\") failed: ");
    buf_dec(&Rp, rc);
    buf_ch(&Rp, ' ');
    buf_str(&Rp, errno_name(rc));
    if (rc == -EACCES) buf_str(&Rp, " (permission denied by the kernel)");
    else if (rc == -EPERM) buf_str(&Rp, " (operation not permitted by the kernel)");
    else if (rc == -ENOENT) buf_str(&Rp, " (no such file or directory)");
}

static int t_list(void) {
    long fd = k_open(path_a, O_RDONLY, 0);
    if (fd < 0) { err_call("open", path_a, fd); return 0; }
    int ok = 1;
    for (;;) {
        long n = k_getdents64(fd, io, sizeof(io));
        if (n < 0) { err_call("getdents64", path_a, n); ok = 0; break; }
        if (n == 0) break;
        for (long pos = 0; pos < n;) {
            struct k_dirent64 *d = (struct k_dirent64 *)(io + pos);
            buf_str(&Rp, d->d_name);
            if (d->d_type == DT_DIR) buf_ch(&Rp, '/');
            buf_ch(&Rp, '\n');
            pos += d->d_reclen;
        }
    }
    k_close(fd);
    if (ok && !Rp.len) buf_str(&Rp, "(empty directory)");
    return ok;
}

static int t_read(void) {
    long fd = k_open(path_a, O_RDONLY, 0);
    if (fd < 0) { err_call("open", path_a, fd); return 0; }
    long total = 0;
    for (;;) {
        long n = k_read(fd, io, sizeof(io));
        if (n < 0) { k_close(fd); buf_reset(&Rp); err_call("read", path_a, n); return 0; }
        if (n == 0) break;
        if (total + n > PROTO_MAX_REPLY - 64) {
            buf_put(&Rp, io, (size_t)(PROTO_MAX_REPLY - 64 - total));
            buf_str(&Rp, "\n[... truncated]");
            break;
        }
        buf_put(&Rp, io, (size_t)n);
        total += n;
    }
    k_close(fd);
    if (!total) buf_str(&Rp, "(empty file)");
    return 1;
}

static int write_content(const char *content, long cl) {
    long fd = k_open(path_a, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) { err_call("open", path_a, fd); return 0; }
    long w = write_full(fd, content, (size_t)cl);
    k_close(fd);
    if (w < 0) { err_call("write", path_a, w); return 0; }
    buf_str(&Rp, "wrote ");
    buf_dec(&Rp, w);
    buf_str(&Rp, " bytes to ");
    buf_str(&Rp, path_a);
    return 1;
}

static int t_stat(void) {
    struct k_stat st;
    long rc = k_stat(path_a, &st);
    if (rc < 0) { err_call("stat", path_a, rc); return 0; }
    buf_str(&Rp, (st.st_mode & S_IFMT) == S_IFDIR ? "directory" : "regular file");
    buf_str(&Rp, ", mode 0");
    buf_hex(&Rp, (st.st_mode >> 6) & 7, 1);
    buf_hex(&Rp, (st.st_mode >> 3) & 7, 1);
    buf_hex(&Rp, st.st_mode & 7, 1);
    buf_str(&Rp, ", owner uid ");
    buf_udec(&Rp, st.st_uid);
    buf_str(&Rp, ", size ");
    buf_udec(&Rp, st.st_size);
    buf_str(&Rp, " bytes (you are uid 2)");
    return 1;
}

static int chmod_octal(const char *m) {
    unsigned mode = 0;
    for (const char *p = m; *p; ++p) {
        if (*p < '0' || *p > '7') { buf_str(&Rp, "mode must be octal"); return 0; }
        mode = mode * 8 + (unsigned)(*p - '0');
    }
    long rc = k_chmod(path_a, mode & 0777);
    if (rc < 0) { err_call("chmod", path_a, rc); return 0; }
    buf_str(&Rp, "mode of ");
    buf_str(&Rp, path_a);
    buf_str(&Rp, " is now 0");
    buf_str(&Rp, m);
    return 1;
}

static int t_rename(void) {
    long rc = k_rename(path_a, path_b);
    if (rc < 0) { err_call("rename", path_a, rc); return 0; }
    buf_str(&Rp, "renamed ");
    buf_str(&Rp, path_a);
    buf_str(&Rp, " -> ");
    buf_str(&Rp, path_b);
    return 1;
}

static int t_run(void) {
    int fds[2];
    long rc = k_pipe2(fds, 0);
    if (rc < 0) { err_call("pipe2", path_a, rc); return 0; }
    long child = k_fork();
    if (child == 0) {
        /* the pipe's read end may itself be fd 2: drop it before wiring stdout/stderr */
        k_close(fds[0]);
        if (k_dup2(fds[1], 1) < 0 || k_dup2(fds[1], 2) < 0) k_exit_group(126);
        if (fds[1] > 2) k_close(fds[1]);
        char *argv[] = {"tinycc", path_a, 0}, *envp[] = {0};
        long e = k_execve("/work/bin/tinycc", argv, envp);
        char m[64];
        struct buf b = BUF_INIT(m);
        buf_str(&b, "execve failed: ");
        buf_dec(&b, e);
        buf_ch(&b, '\n');
        write_full(1, b.p, b.len);
        k_exit_group(127);
    }
    k_close(fds[1]);
    if (child < 0) { k_close(fds[0]); err_call("fork", path_a, child); return 0; }
    size_t outlen = 0;
    static char outbuf[PROTO_MAX_REPLY - 128];
    for (;;) {
        long n = k_read(fds[0], io, sizeof(io));
        if (n == -EAGAIN) {
            struct k_pollfd p = {(int32_t)fds[0], POLLIN, 0};
            k_poll(&p, 1, -1);
            continue;
        }
        if (n <= 0) break;
        size_t take = (size_t)n;
        if (take > sizeof(outbuf) - outlen) take = sizeof(outbuf) - outlen;
        memcpy(outbuf + outlen, io, take);
        outlen += take;
    }
    k_close(fds[0]);
    int status = 0;
    long w;
    do { w = k_wait4(child, &status, 0, 0); } while (w == -EAGAIN);
    if (w != child) { err_call("wait4", path_a, w); return 0; }
    buf_str(&Rp, "[pid ");
    buf_dec(&Rp, child);
    if ((status & 0x7f) == 0) { buf_str(&Rp, " exited with status "); buf_dec(&Rp, (status >> 8) & 0xff); }
    else { buf_str(&Rp, " killed by signal "); buf_dec(&Rp, status & 0x7f); }
    buf_str(&Rp, "]\n");
    buf_put(&Rp, outbuf, outlen);
    return (status & 0xffff) == 0;
}

/* Keep the call's arguments explicit across open, write, close and chmod. */
__attribute__((noinline)) static int install_file(const char *p, unsigned mode,
                                                 const uint8_t *data, size_t len) {
    long fd = k_open(p, O_WRONLY | O_CREAT | O_TRUNC, mode);
    if (fd < 0) return 0;
    long w = write_full(fd, data, len);
    long rc = k_close(fd);
    return w >= 0 && rc >= 0 && k_chmod(p, mode) >= 0;
}

__attribute__((noinline)) static int install_files(void) {
    int ok = 1;
    for (unsigned i = 0; i < sizeof(p2_files) / sizeof(p2_files[0]); ++i) {
        const char *p = p2_files[i].path;
        size_t n = strlen(p);
        if (n >= MAX_PATH_LEN || strncmp(p, "/work/", 6)) return 0;
        memcpy(path_a, p, n + 1);
        for (size_t j = 6; j < n; ++j) {
            if (path_a[j] != '/') continue;
            path_a[j] = 0;
            long rc = k_mkdir(path_a, 0755);
            if (rc < 0 && rc != -EEXIST) return 0;
            path_a[j] = '/';
        }
        if (!install_file(p, p2_files[i].mode, p2_files[i].data, p2_files[i].len)) ok = 0;
    }
    return ok;
}

#endif
