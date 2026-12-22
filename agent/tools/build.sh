#!/usr/bin/env bash
# Build the tools process with TinyCC and the specified initial workspace.
set -euo pipefail
umask 077
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
OUT=${1:?usage: build.sh OUT WORKSPACE TINYCC_ELF}
WORK=${2:?usage: build.sh OUT WORKSPACE TINYCC_ELF}
TINYCC=${3:?usage: build.sh OUT WORKSPACE TINYCC_ELF}
mkdir -p "$OUT/obj"
CC=${CC:-clang}
LD=${LD:-ld.lld}
CFLAGS=(-target x86_64-unknown-none-elf -O1 -ffreestanding -nostdlib -fpie
  -mcmodel=small -mgeneral-regs-only -mno-red-zone -mno-mmx -mno-sse -mno-sse2
  -mno-avx -fno-vectorize -fno-slp-vectorize -fno-jump-tables -fno-stack-protector
  -fno-asynchronous-unwind-tables -fno-builtin -std=c11 -fno-common -Wall -Wextra -Werror
  -ffunction-sections -fdata-sections -I"$OUT" -I"$ROOT/kernel/include")
ASFLAGS=(-target x86_64-unknown-none-elf -fno-pie -mcmodel=small -Wall -Werror)
LDFLAGS=(-nostdlib -static -no-pie --gc-sections -z max-page-size=4096 -z noexecstack
  -T "$HERE/tools.ld")

compile() {
    # Keep the integrated assembler's 15-byte alignment nops when we
    # split compilation to place the literal pool in proof order.
    "$CC" "${CFLAGS[@]}" -S "$HERE/$2" -o - |
        python3 "$HERE/literals.py" |
        "$CC" -cc1as -triple x86_64-unknown-none-elf -target-feature +fast-15bytenop \
            -filetype obj -o "$OUT/obj/$1.o" -
}

check_image() {
    local name=$1
    shift
    local objects=("$OUT/obj/crt0.o")
    for obj in "$@"; do objects+=("$OUT/obj/$obj.o"); done
    "$LD" "${LDFLAGS[@]}" -o "$OUT/$name.elf" "${objects[@]}"
    if (( $(wc -c < "$OUT/$name.elf") > 0x180000 )); then
        echo "$name.elf exceeds the kernel's 1.5 MiB boot module limit" >&2
        exit 1
    fi
    python3 "$ROOT/kernel/gate_elf.py" --mode user "$OUT/$name.elf" > "$OUT/$name.gate"
    grep '^gate_elf.py' "$OUT/$name.gate"
    llvm-objdump -d --no-show-raw-insn "$OUT/$name.elf" > "$OUT/$name.disasm"
    sha256sum "$OUT/$name.elf"
}

"$CC" "${ASFLAGS[@]}" -c "$HERE/../lib/crt0.S" -o "$OUT/obj/crt0.o"
compile ulib ../lib/ulib.c
python3 "$HERE/files.py" "$OUT/p2_files.h" --tinycc "$TINYCC" --work "$WORK"
compile arguments arguments.c
compile tools tools.c
# Link workspace data last to keep the parser and library tables at fixed addresses.
check_image tools arguments ulib tools
