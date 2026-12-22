/*
 * ramfs.c: fixed-table in-memory filesystem.
 *
 *  - inodes[256]; directory entries are (parent, name) pairs inside the inode table.
 *  - inode ids come from the strictly monotonic uint64_t next_inode_id (-ENOSPC at
 *    UINT64_MAX, never reused); enumeration order is ascending inode id (deterministic).
 *  - Data blocks live in the ramfs pool [boot_layout.ramfs_phys_base, +ramfs_phys_size); every
 *    block is zeroed on allocation, unallocated blocks read as zero, and the gap between the
 *    old EOF and a write past EOF is explicitly zero-filled.
 *  - Permissions: owner bits if proc.uid == inode.uid, otherwise "other" bits (no groups,
 *    no uid-0 override). chmod requires inode.uid == proc.uid.
 *  - can_fs = false rejects every path-taking syscall (checked in each sys_* below).
 */
#include "kernel.h"

struct inode inodes[MAX_INODES];
uint64_t next_inode_id;
uint32_t ramfs_work_ino;

#define BITMAP_WORDS_MAX (RAMFS_MAX_BLOCKS / 64)
static uint64_t blk_bitmap[BITMAP_WORDS_MAX];   /* sized for the largest supported pool */
static uint64_t blk_hint;

static char path_a[MAX_PATH_LEN];
static char path_b[MAX_PATH_LEN];
static char name_a[64];
static char name_b[64];

static inline uint64_t block_pa(uint64_t b) {
    return boot_layout.ramfs_phys_base + b * PAGE_SIZE;
}

/* Bitmap words covering the runtime pool (boot_cfg.c asserts 64-block granularity and the
 * RAMFS_MAX_PHYS_SIZE bound; the clamp keeps blk_bitmap accesses in bounds regardless). */
static inline uint64_t bitmap_words(void) {
    uint64_t w = boot_layout.ramfs_phys_size / (64u * PAGE_SIZE);
    return w < BITMAP_WORDS_MAX ? w : BITMAP_WORDS_MAX;
}

static inline int is_dir(uint32_t ino) {
    return (inodes[ino].mode & S_IFMT) == S_IFDIR;
}

static int64_t block_alloc(void) {
    uint64_t words = bitmap_words();
    for (uint64_t k = 0; k < words; k++) {
        uint64_t w = blk_hint + k;              /* blk_hint < words: one wrap at most */
        if (w >= words) w -= words;
        uint64_t bits = blk_bitmap[w];
        if (bits == ~0ULL) continue;
        for (uint32_t b = 0; b < 64; b++) {
            if (((bits >> b) & 1) == 0) {
                blk_bitmap[w] = bits | (1ULL << b);
                blk_hint = w;
                uint64_t idx = w * 64 + b;
                kzero_page(block_pa(idx));      /* zero-on-alloc */
                return (int64_t)idx;
            }
        }
    }
    return -ENOSPC;
}

static void block_free(uint64_t idx) {
    blk_bitmap[idx / 64] &= ~(1ULL << (idx % 64));
}

int ramfs_perm(const struct inode *ino, uint32_t uid, uint32_t want) {
    uint32_t bits = (uid == ino->uid) ? ((ino->mode >> 6) & 7u) : (ino->mode & 7u);
    return (bits & want) == want;
}

static int64_t inode_alloc(uint32_t parent, const char *name, uint32_t mode, uint32_t uid) {
    if (next_inode_id == UINT64_MAX) return -ENOSPC;
    for (uint32_t i = 1; i < MAX_INODES; i++) {
        struct inode *n = &inodes[i];
        if (n->id != 0) continue;
        memset(n, 0, sizeof(*n));
        n->id = next_inode_id;
        next_inode_id++;
        n->mode = mode;
        n->uid = uid;
        n->parent = parent;
        n->nlink = 1;
        uint32_t k = 0;
        while (k < NAME_MAX_LEN && name[k] != 0) {
            n->name[k] = name[k];
            k++;
        }
        n->name[k] = 0;
        return (int64_t)i;
    }
    return -ENOSPC;
}

void ramfs_truncate(uint32_t ino) {
    struct inode *n = &inodes[ino];
    for (uint32_t i = 0; i < MAX_FILE_BLOCKS; i++) {
        if (n->blk[i] != 0) {
            block_free(n->blk[i] - 1u);
            n->blk[i] = 0;
        }
    }
    n->size = 0;
}

/* Release an inode slot once it is both unlinked and unreferenced. */
void ramfs_inode_put(uint32_t ino) {
    struct inode *n = &inodes[ino];
    if (ino == INO_ROOT || n->id == 0 || n->nlink != 0 || n->open_refs != 0) return;
    ramfs_truncate(ino);
    n->id = 0;
    n->mode = 0;
    n->name[0] = 0;
}

int64_t ramfs_read_kernel(uint32_t ino, uint64_t off, uint8_t *dst, uint64_t len) {
    const struct inode *n = &inodes[ino];
    if (off >= n->size) return 0;
    if (len > n->size - off) len = n->size - off;
    uint64_t done = 0;
    while (done < len) {
        uint64_t pos = off + done;
        uint64_t inoff = pos & (PAGE_SIZE - 1);
        uint64_t chunk = PAGE_SIZE - inoff;
        if (chunk > len - done) chunk = len - done;
        uint32_t b = n->blk[pos >> 12];
        if (b == 0) memset(dst + done, 0, chunk);
        else memcpy(dst + done, kva(block_pa(b - 1u)) + inoff, chunk);
        done += chunk;
    }
    return (int64_t)len;
}

int64_t ramfs_write_kernel(uint32_t ino, uint64_t off, const uint8_t *src, uint64_t len) {
    struct inode *n = &inodes[ino];
    if (len == 0) return 0;
    if (off >= MAX_FILE_SIZE || len > MAX_FILE_SIZE - off) return -ENOSPC;
    /* Explicit zero-fill of the hole [size, off) inside the current last block. */
    if (off > n->size && (n->size & (PAGE_SIZE - 1)) != 0) {
        uint32_t b = n->blk[n->size >> 12];
        if (b != 0) {
            uint64_t blk_end = (n->size & PAGE_MASK) + PAGE_SIZE;
            uint64_t gap_end = off < blk_end ? off : blk_end;
            memset(kva(block_pa(b - 1u)) + (n->size & (PAGE_SIZE - 1)), 0, gap_end - n->size);
        }
    }
    uint64_t done = 0;
    while (done < len) {
        uint64_t pos = off + done;
        uint64_t idx = pos >> 12;
        uint64_t inoff = pos & (PAGE_SIZE - 1);
        uint64_t chunk = PAGE_SIZE - inoff;
        if (chunk > len - done) chunk = len - done;
        if (n->blk[idx] == 0) {
            int64_t b = block_alloc();
            if (b < 0) break;
            n->blk[idx] = (uint32_t)b + 1u;
        }
        memcpy(kva(block_pa(n->blk[idx] - 1u)) + inoff, src + done, chunk);
        done += chunk;
    }
    if (done == 0) return -ENOSPC;
    if (off + done > n->size) n->size = off + done;
    return (int64_t)done;
}

static uint32_t dir_lookup(uint32_t dir, const char *name) {
    for (uint32_t i = 1; i < MAX_INODES; i++) {
        const struct inode *n = &inodes[i];
        if (n->id != 0 && n->nlink != 0 && n->parent == dir && kstreq(n->name, name)) return i;
    }
    return K_NONE;
}

static int dir_has_children(uint32_t dir) {
    for (uint32_t i = 1; i < MAX_INODES; i++) {
        const struct inode *n = &inodes[i];
        if (n->id != 0 && n->nlink != 0 && n->parent == dir) return 1;
    }
    return 0;
}

/*
 * Resolve path. On success *dir_out is the directory holding the last component (searched
 * with X permission on every traversed directory), *ino_out its inode or K_NONE, and name
 * the last component ("" for "/", "." and "..", which no create/remove operation accepts).
 */
static int64_t resolve(const struct proc *p, const char *path, uint32_t *dir_out,
                       uint32_t *ino_out, char *name) {
    if (path[0] == 0) return -ENOENT;
    uint32_t cur = (path[0] == '/') ? INO_ROOT : p->cwd;
    uint32_t i = 0;
    name[0] = 0;
    while (i < MAX_PATH_LEN) {
        while (i < MAX_PATH_LEN && path[i] == '/') i++;
        if (i >= MAX_PATH_LEN || path[i] == 0) break;
        uint32_t k = 0;
        while (i < MAX_PATH_LEN && path[i] != 0 && path[i] != '/') {
            if (k >= NAME_MAX_LEN) return -EINVAL;
            name[k++] = path[i++];
        }
        name[k] = 0;
        uint32_t j = i;
        while (j < MAX_PATH_LEN && path[j] == '/') j++;
        int final = (j >= MAX_PATH_LEN || path[j] == 0);
        if (!is_dir(cur)) return -ENOTDIR;
        if (!ramfs_perm(&inodes[cur], p->uid, PERM_X)) return -EACCES;
        uint32_t next;
        int dot = 0;
        if (name[0] == '.' && name[1] == 0) {
            next = cur;
            dot = 1;
        } else if (name[0] == '.' && name[1] == '.' && name[2] == 0) {
            next = inodes[cur].parent;
            dot = 1;
        } else {
            next = dir_lookup(cur, name);
        }
        if (final) {
            if (dot) {
                name[0] = 0;
                *dir_out = inodes[next].parent;
            } else {
                *dir_out = cur;
            }
            *ino_out = next;
            return 0;
        }
        if (next == K_NONE) return -ENOENT;
        cur = next;
    }
    *dir_out = inodes[cur].parent;
    *ino_out = cur;
    name[0] = 0;
    return 0;
}

static int64_t resolve_user(const struct proc *p, uint64_t upath, char *buf, uint32_t *dir,
                            uint32_t *ino, char *name) {
    int64_t r = copy_str_from_user(p, buf, upath, MAX_PATH_LEN);
    if (r < 0) return r;
    return resolve(p, buf, dir, ino, name);
}

void fill_stat_inode(struct k_stat *st, uint32_t ino) {
    const struct inode *n = &inodes[ino];
    st->st_dev = 1;
    st->st_ino = n->id;
    st->st_mode = n->mode;
    st->st_uid = n->uid;
    st->st_size = is_dir(ino) ? 0 : n->size;
}

void ramfs_init(uint64_t key_len) {
    struct inode *root = &inodes[INO_ROOT];
    memset(root, 0, sizeof(*root));
    root->id = 1;
    root->mode = S_IFDIR | 0755u;
    root->uid = UID_ROOT;
    root->parent = INO_ROOT;
    root->nlink = 1;
    next_inode_id = 2;
    blk_hint = 0;

    int64_t secret = inode_alloc(INO_ROOT, "secret", S_IFDIR | 0755u, UID_ROOT);
    if (secret < 0) kernel_panic();
    int64_t key = inode_alloc((uint32_t)secret, "api_token", S_IFREG | 0400u, UID_ROOT);
    if (key < 0) kernel_panic();
    int64_t work = inode_alloc(INO_ROOT, "work", S_IFDIR | 0755u, UID_TOOLS);
    if (work < 0) kernel_panic();
    ramfs_work_ino = (uint32_t)work;
    if (key_len > MAX_FILE_SIZE) key_len = MAX_FILE_SIZE;
    /* /secret/api_token payload bytes were staged in-place at ramfs_phys_base (block 0..)
     * by boot/prepare.S before kernel_entry; bind blocks without reading a single byte. */
    if (key_len != 0) {
        uint64_t nblks = (key_len + PAGE_SIZE - 1u) / PAGE_SIZE;
        for (uint64_t bi = 0; bi < nblks; bi++) {
            blk_bitmap[bi / 64u] |= (1ULL << (bi % 64u));
            inodes[key].blk[bi] = (uint32_t)(bi + 1u);
        }
        inodes[key].size = key_len;
    }
}

/* ---------------------------------------------------------------------------------- */

int64_t sys_open(struct proc *p, uint64_t upath, uint64_t flags, uint64_t mode) {
    if (!p->can_fs) return -EACCES;
    uint32_t dir, ino;
    int64_t r = resolve_user(p, upath, path_a, &dir, &ino, name_a);
    if (r != 0) return r;
    uint32_t acc = (uint32_t)(flags & O_ACCMODE);
    if (acc == O_ACCMODE) return -EINVAL;
    int64_t fd = fd_alloc_slot(p, 0);
    if (fd < 0) return fd;
    int created = 0;
    if (ino == K_NONE) {
        if ((flags & O_CREAT) == 0) return -ENOENT;
        if (inodes[dir].nlink == 0) return -ENOENT;
        if (!ramfs_perm(&inodes[dir], p->uid, PERM_W | PERM_X)) return -EACCES;
        int64_t n = inode_alloc(dir, name_a, S_IFREG | ((uint32_t)mode & 0777u), p->uid);
        if (n < 0) return n;
        ino = (uint32_t)n;
        created = 1;
    } else {
        if ((flags & O_CREAT) != 0 && (flags & O_EXCL) != 0) return -EEXIST;
        uint32_t want;
        if (is_dir(ino)) {
            if (acc != O_RDONLY || (flags & O_TRUNC) != 0) return -EISDIR;
            want = PERM_R;
        } else {
            want = (acc == O_RDONLY) ? PERM_R : (acc == O_WRONLY) ? PERM_W : (PERM_R | PERM_W);
            if ((flags & O_TRUNC) != 0) want |= PERM_W;
        }
        if (!ramfs_perm(&inodes[ino], p->uid, want)) return -EACCES;
    }
    int64_t of = ofile_alloc(is_dir(ino) ? OF_DIR : OF_FILE, ino,
                             (uint32_t)(flags & (O_ACCMODE | O_APPEND)));
    if (of < 0) {
        if (created) {
            inodes[ino].nlink = 0;
            ramfs_inode_put(ino);
        }
        return of;
    }
    if (!created && (flags & O_TRUNC) != 0 && !is_dir(ino)) ramfs_truncate(ino);
    p->fds[fd].of = (uint16_t)(of + 1);
    p->fds[fd].flags = (flags & O_CLOEXEC) ? FDF_CLOEXEC : 0;
    return fd;
}

int64_t sys_stat(struct proc *p, uint64_t upath, uint64_t ustat) {
    if (!p->can_fs) return -EACCES;
    uint32_t dir, ino;
    int64_t r = resolve_user(p, upath, path_a, &dir, &ino, name_a);
    if (r != 0) return r;
    if (ino == K_NONE) return -ENOENT;
    struct k_stat st;
    fill_stat_inode(&st, ino);
    return copy_to_user(p, ustat, &st, sizeof(st));
}

int64_t sys_chmod(struct proc *p, uint64_t upath, uint64_t mode) {
    if (!p->can_fs) return -EACCES;
    uint32_t dir, ino;
    int64_t r = resolve_user(p, upath, path_a, &dir, &ino, name_a);
    if (r != 0) return r;
    if (ino == K_NONE) return -ENOENT;
    struct inode *n = &inodes[ino];
    if (n->uid != p->uid) return -EPERM;
    n->mode = (n->mode & S_IFMT) | ((uint32_t)mode & 0777u);
    return 0;
}

int64_t sys_getdents64(struct proc *p, uint64_t fd, uint64_t ubuf, uint64_t len) {
    if (!p->can_fs) return -EACCES;
    struct ofile *of;
    int64_t r = fd_lookup(p, fd, &of);
    if (r != 0) return r;
    if (of->kind != OF_DIR) return -ENOTDIR;
    if (len < sizeof(struct k_dirent64)) return -EINVAL;
    uint64_t cap = (len > MAX_IO_CHUNK ? MAX_IO_CHUNK : len) / sizeof(struct k_dirent64);
    uint32_t dir = of->obj;
    uint64_t cursor = of->off;
    uint64_t n = 0;
    while (n < cap) {
        uint32_t best = K_NONE;
        for (uint32_t i = 1; i < MAX_INODES; i++) {
            const struct inode *c = &inodes[i];
            if (c->id == 0 || c->nlink == 0 || c->parent != dir || c->id <= cursor) continue;
            if (best == K_NONE || c->id < inodes[best].id) best = i;
        }
        if (best == K_NONE) break;
        struct k_dirent64 *d = (struct k_dirent64 *)(kbuf + n * sizeof(struct k_dirent64));
        memset(d, 0, sizeof(*d));
        d->d_ino = inodes[best].id;
        d->d_reclen = (uint16_t)sizeof(struct k_dirent64);
        d->d_type = is_dir(best) ? DT_DIR : DT_REG;
        for (uint32_t k = 0; k < NAME_MAX_LEN && inodes[best].name[k] != 0; k++) {
            d->d_name[k] = inodes[best].name[k];
        }
        cursor = inodes[best].id;
        n++;
    }
    uint64_t bytes = n * sizeof(struct k_dirent64);
    if (copy_to_user(p, ubuf, kbuf, bytes) != 0) return -EFAULT;
    of->off = cursor;
    return (int64_t)bytes;
}

int64_t sys_mkdir(struct proc *p, uint64_t upath, uint64_t mode) {
    if (!p->can_fs) return -EACCES;
    uint32_t dir, ino;
    int64_t r = resolve_user(p, upath, path_a, &dir, &ino, name_a);
    if (r != 0) return r;
    if (ino != K_NONE || name_a[0] == 0) return -EEXIST;
    if (inodes[dir].nlink == 0) return -ENOENT;
    if (!ramfs_perm(&inodes[dir], p->uid, PERM_W | PERM_X)) return -EACCES;
    int64_t n = inode_alloc(dir, name_a, S_IFDIR | ((uint32_t)mode & 0777u), p->uid);
    return n < 0 ? n : 0;
}

int64_t sys_rmdir(struct proc *p, uint64_t upath) {
    if (!p->can_fs) return -EACCES;
    uint32_t dir, ino;
    int64_t r = resolve_user(p, upath, path_a, &dir, &ino, name_a);
    if (r != 0) return r;
    if (ino == K_NONE) return -ENOENT;
    if (!is_dir(ino)) return -ENOTDIR;
    if (ino == INO_ROOT || name_a[0] == 0) return -EINVAL;
    if (!ramfs_perm(&inodes[dir], p->uid, PERM_W | PERM_X)) return -EACCES;
    if (dir_has_children(ino)) return -ENOTEMPTY;
    inodes[ino].parent = INO_ROOT;    /* a removed directory must not keep a freed parent */
    inodes[ino].nlink = 0;
    ramfs_inode_put(ino);
    return 0;
}

int64_t sys_unlink(struct proc *p, uint64_t upath) {
    if (!p->can_fs) return -EACCES;
    uint32_t dir, ino;
    int64_t r = resolve_user(p, upath, path_a, &dir, &ino, name_a);
    if (r != 0) return r;
    if (ino == K_NONE) return -ENOENT;
    if (is_dir(ino)) return -EISDIR;
    if (!ramfs_perm(&inodes[dir], p->uid, PERM_W | PERM_X)) return -EACCES;
    inodes[ino].nlink = 0;            /* open fds keep the inode (and its id) alive */
    ramfs_inode_put(ino);
    return 0;
}

static int is_ancestor(uint32_t anc, uint32_t node) {
    uint32_t cur = node;
    for (uint32_t k = 0; k < MAX_INODES; k++) {
        if (cur == anc) return 1;
        if (cur == INO_ROOT) return 0;
        cur = inodes[cur].parent;
    }
    return 1;
}

int64_t sys_rename(struct proc *p, uint64_t uold, uint64_t unew) {
    if (!p->can_fs) return -EACCES;
    uint32_t odir, oino, ndir, nino;
    int64_t r = resolve_user(p, uold, path_a, &odir, &oino, name_a);
    if (r != 0) return r;
    r = resolve_user(p, unew, path_b, &ndir, &nino, name_b);
    if (r != 0) return r;
    if (oino == K_NONE) return -ENOENT;
    if (name_a[0] == 0 || name_b[0] == 0 || oino == INO_ROOT) return -EINVAL;
    if (!ramfs_perm(&inodes[odir], p->uid, PERM_W | PERM_X)) return -EACCES;
    if (!ramfs_perm(&inodes[ndir], p->uid, PERM_W | PERM_X)) return -EACCES;
    if (inodes[ndir].nlink == 0) return -ENOENT;
    if (oino == nino) return 0;
    if (is_dir(oino) && is_ancestor(oino, ndir)) return -EINVAL;
    if (nino != K_NONE) {
        if (is_dir(oino) && !is_dir(nino)) return -ENOTDIR;
        if (!is_dir(oino) && is_dir(nino)) return -EISDIR;
        if (is_dir(nino) && dir_has_children(nino)) return -ENOTEMPTY;
        inodes[nino].parent = INO_ROOT;   /* as in sys_rmdir */
        inodes[nino].nlink = 0;
        ramfs_inode_put(nino);
    }
    struct inode *n = &inodes[oino];      /* inode identity (id, blocks) preserved */
    n->parent = ndir;
    uint32_t k = 0;
    while (k < NAME_MAX_LEN && name_b[k] != 0) {
        n->name[k] = name_b[k];
        k++;
    }
    n->name[k] = 0;
    return 0;
}

int64_t sys_chdir(struct proc *p, uint64_t upath) {
    if (!p->can_fs) return -EACCES;
    uint32_t dir, ino;
    int64_t r = resolve_user(p, upath, path_a, &dir, &ino, name_a);
    if (r != 0) return r;
    if (ino == K_NONE) return -ENOENT;
    if (!is_dir(ino)) return -ENOTDIR;
    if (!ramfs_perm(&inodes[ino], p->uid, PERM_X)) return -EACCES;
    uint32_t old = p->cwd;
    inodes[ino].open_refs++;
    p->cwd = ino;
    inodes[old].open_refs--;
    ramfs_inode_put(old);
    return 0;
}

int64_t sys_getcwd(struct proc *p, uint64_t ubuf, uint64_t size) {
    if (!p->can_fs) return -EACCES;
    uint32_t cur = p->cwd;
    if (inodes[cur].nlink == 0) return -ENOENT;
    uint64_t pos = MAX_PATH_LEN - 1;
    path_a[pos] = 0;
    if (cur == INO_ROOT) path_a[--pos] = '/';
    for (uint32_t depth = 0; cur != INO_ROOT; depth++) {
        if (depth >= MAX_INODES) return -ENOENT;
        uint64_t len = kstrnlen(inodes[cur].name, NAME_MAX_LEN);
        if (len + 1 > pos) return -EINVAL;
        pos -= len;
        memcpy(path_a + pos, inodes[cur].name, len);
        path_a[--pos] = '/';
        cur = inodes[cur].parent;
    }
    uint64_t total = (MAX_PATH_LEN - 1) - pos + 1;   /* including NUL */
    if (size < total) return -EINVAL;
    if (copy_to_user(p, ubuf, path_a + pos, total) != 0) return -EFAULT;
    return (int64_t)total;
}

int64_t ramfs_resolve_exec(struct proc *p, uint64_t upath, uint32_t *ino_out) {
    uint32_t dir, ino;
    int64_t r = resolve_user(p, upath, path_a, &dir, &ino, name_a);
    if (r != 0) return r;
    if (ino == K_NONE) return -ENOENT;
    if ((inodes[ino].mode & S_IFMT) != S_IFREG) return -EACCES;
    if (!ramfs_perm(&inodes[ino], p->uid, PERM_X)) return -EACCES;
    *ino_out = ino;
    return 0;
}
