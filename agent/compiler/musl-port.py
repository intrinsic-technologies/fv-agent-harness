"""Adapt a fresh x86-64 musl source tree for the static, single-threaded compiler."""

from pathlib import Path
import re
import shutil
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def syscall_header():
    # musl's internal syscall.h casts each argument to long before calling
    # __syscallN. Keep that interface, including for __syscall_cp's weak path.
    header = """#define __SYSCALL_LL_E(x) (x)
#define __SYSCALL_LL_O(x) (x)
#define IPC_64 0

hidden long __fv_syscall(long, long, long, long, long, long, long);
"""
    for argc in range(7):
        args = ["n", *"abcdef"[:argc]]
        params = ", ".join("long " + arg for arg in args)
        padded = ", ".join(args + ["0"] * (6 - argc))
        header += f"""
static inline long __syscall{argc}({params})
{{
    return __fv_syscall({padded});
}}
"""
    return header


def adapt(src):
    if (src / "VERSION").read_text().strip() != "1.2.5":
        raise SystemExit("expected musl 1.2.5")

    # __init_tp sets FS before C code may use errno or any other TLS.
    # This assembler entry bypasses musl's C syscall helpers.
    abi = ROOT / "kernel/include/abi.h"
    tls = src / "src/thread/x86_64/__set_thread_area.s"
    definitions = abi.read_text()
    nr, = re.findall(r"\bSYS_ARCH_PRCTL\s*=\s*(\d+)", definitions)
    set_fs, = re.findall(r"#define\s+ARCH_SET_FS\s+(\w+)", definitions)
    asm = tls.read_text()
    if "$158,%eax" not in asm or "$0x1002,%edi" not in asm:
        raise SystemExit("unexpected musl arch_prctl startup sequence")
    asm = asm.replace("$158,%eax", f"${nr},%eax")
    tls.write_text(asm.replace("$0x1002,%edi", f"${set_fs},%edi"))

    (src / "arch/x86_64/syscall_arch.h").write_text(syscall_header())
    # Keep the guest ABI private to one translation unit. musl's makefile
    # automatically includes src/misc/*.c in libc.a.
    misc = src / "src/misc"
    shutil.copyfile(abi, misc / "abi.h")
    shutil.copyfile(ROOT / "agent/lib/sys.h", misc / "fv_sys.h")
    shutil.copyfile(HERE / "syscall.c", misc / "fv_syscall.c")


if __name__ == "__main__":
    adapt(Path(sys.argv[1]))
