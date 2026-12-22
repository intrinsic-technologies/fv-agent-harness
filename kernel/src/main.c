/* Launch the three fixed roles from the canonical metal handoff. */
#include "kernel.h"
#include "../include/start_page.h"

static inline __attribute__((always_inline)) uint32_t rd32(const uint8_t *b) {
    return (uint32_t)b[0] | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) |
           ((uint32_t)b[3] << 24);
}

static void install_fd(struct proc *p, uint32_t fd, uint32_t of, uint8_t flags) {
    p->fds[fd].of = (uint16_t)(of + 1u);
    p->fds[fd].flags = flags;
}

_Static_assert(START_PAGE_VA == USER_STACK_BOTTOM, "service launch page");
_Static_assert(sizeof(struct start_page) == PAGE_SIZE, "one stack page");

__attribute__((noinline))
static void boot_pipe(unsigned reader, unsigned rd, unsigned writer, unsigned wr) {
    uint32_t a, b;
    if (pipe_create(&a, &b) != 0) kernel_panic();
    install_fd(&procs[reader], rd, a, FDF_KERNEL_CLOEXEC);
    install_fd(&procs[writer], wr, b, FDF_KERNEL_CLOEXEC);
}

__attribute__((noinline))
static void boot_role(unsigned slot, const uint8_t *mod, const char *name,
                      uint32_t uid, uint32_t net, uint32_t fs) {
    uint32_t lo = rd32(mod), hi = rd32(mod + 4);
    if (lo != 0x900000u + slot * 0x200000u || hi <= lo || hi - lo > 0x180000u)
        kernel_panic();
    proc_init_boot(slot, uid, net, fs, fs);
    if (proc_boot_image(&procs[slot], lo, hi - lo, name) != 0) kernel_panic();
}

__attribute__((noinline, noreturn))
static void boot_roles(void) {
    const uint8_t *mods = kva(0x802000);
    boot_role(ROLE_SERVICE, mods, "service", UID_AGENT, 1, 0);
    boot_role(ROLE_TOOLS, mods + 16, "tools", UID_TOOLS, 0, 1);
    boot_role(ROLE_CORE, mods + 48, "core", ROLE_CORE_UID, 0, 0);
    inodes[INO_ROOT].open_refs--;
    inodes[ramfs_work_ino].open_refs++;
    procs[ROLE_TOOLS].cwd = ramfs_work_ino;

    boot_pipe(ROLE_SERVICE, ROLE_SERVICE_REQUEST, ROLE_CORE, ROLE_CORE_REQUEST);
    boot_pipe(ROLE_CORE, ROLE_CORE_REPLY, ROLE_SERVICE, ROLE_SERVICE_REPLY);
    boot_pipe(ROLE_TOOLS, ROLE_TOOLS_COMMAND, ROLE_CORE, ROLE_CORE_COMMAND);
    boot_pipe(ROLE_CORE, ROLE_CORE_RESULT, ROLE_TOOLS, ROLE_TOOLS_RESULT);

    uint64_t dst = user_va_to_pa(&procs[ROLE_SERVICE], START_PAGE_VA);
    if (dst != slot_phys_base(ROLE_SERVICE) + (START_PAGE_VA - USER_VA_BASE)) kernel_panic();
    initialize_start_page(kva(dst));
    kernel_start_user();
}

void kernel_main(uint64_t key_len) {
    const struct metal_boot_params *params = (const void *)kva(METAL_BOOT_PARAMS);
    rng_init(params->seed);
    clock_init(params->epoch_sec);
    paging_init();
    ramfs_init(key_len);
    nic_init();
    boot_roles();
}
