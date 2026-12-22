/* One guest command compiles and links a C file, then replaces the compiler
 * process with the native executable. Both write to the same output pipe. */
#include "../lib/sys.h"
#include <stdio.h>
#include <string.h>
#include "libtcc.h"

#define CC_ROOT "/work/.cc"
#define PROGRAM CC_ROOT "/last.elf"
#include "runtime.h"

static int report(const char *operation, const char *path, long rc) {
    fprintf(stderr, "tinycc: %s %s failed (%ld)\n", operation, path, rc);
    return 2;
}

/* Recreate the link inputs on each run. The previous program can change
 * workspace contents, and RAMFS writes can be shorter than requested. */
static int install_runtime(void) {
    static const char *const dirs[] = {CC_ROOT, CC_ROOT "/include", CC_ROOT "/include/bits"};
    for (size_t i = 0; i < sizeof(dirs) / sizeof(dirs[0]); ++i) {
        long rc = k_mkdir(dirs[i], 0700);
        if (rc < 0 && rc != -EEXIST) return report("mkdir", dirs[i], rc);
    }
    for (size_t i = 0; i < sizeof(runtime) / sizeof(runtime[0]); ++i) {
        const char *path = runtime[i].path;
        long fd = k_open(path, O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd < 0) return report("open", path, fd);
        for (size_t off = 0; off < runtime[i].size;) {
            size_t left = runtime[i].size - off;
            long n = k_write(fd, runtime[i].data + off, left > MAX_IO_CHUNK ? MAX_IO_CHUNK : left);
            if (n <= 0) {
                k_close(fd);
                return report("write", path, n);
            }
            off += n;
        }
        long rc = k_close(fd);
        if (rc < 0) return report("close", path, rc);
    }
    return 0;
}

int main(int argc, char **argv) {
    /* The kernel excludes the controller pipes at fork. fd 0 is already free. */
    k_close(0);
    if (argc != 2) {
        fputs("usage: tinycc SOURCE.c\n", stderr);
        return 2;
    }
    size_t n = strlen(argv[1]);
    if (n < 3 || strcmp(argv[1] + n - 2, ".c")) {
        fputs("tinycc expects a .c file\n", stderr);
        return 2;
    }
    if (install_runtime()) return 2;
    TCCState *s = tcc_new();
    if (!s) return 2;
    int failed = tcc_set_options(s, "-nostdinc -nostdlib -static -Wl,-Ttext=0x100000000") < 0 ||
        tcc_set_output_type(s, TCC_OUTPUT_EXE) < 0 ||
        tcc_add_sysinclude_path(s, CC_ROOT "/include") < 0 ||
        tcc_add_file(s, CC_ROOT "/runtime.o") < 0 ||
        tcc_add_file(s, argv[1]) < 0 ||
        tcc_output_file(s, PROGRAM) < 0;
    tcc_delete(s);
    if (failed) return 1;
    long rc = k_chmod(PROGRAM, 0700);
    if (rc < 0) return report("chmod", PROGRAM, rc);
    char *const args[] = { PROGRAM, NULL };
    char *const env[] = { NULL };
    /* TinyCC can reuse the closed stdin descriptor for an input file. */
    k_close(0);
    return report("execve", PROGRAM, k_execve(PROGRAM, args, env));
}
