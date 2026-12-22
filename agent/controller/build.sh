#!/usr/bin/env bash
# build.sh OUT INPUTS [--model M] [--effort E]
set -euo pipefail
umask 077
export PYTHONDONTWRITEBYTECODE=1
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
OUT=${1:?usage: build.sh OUT INPUTS}
shift
CC=${CC:-clang}
LD=${LD:-ld.lld}
CFLAGS=(-target x86_64-unknown-none-elf -O1 -ffreestanding -nostdlib -fpie
  -mcmodel=small -mgeneral-regs-only -mno-red-zone -mno-mmx -mno-sse -mno-sse2
  -mno-avx -fno-vectorize -fno-slp-vectorize -fno-jump-tables -fno-stack-protector
  -fno-asynchronous-unwind-tables -fno-builtin -std=c11 -fno-common -Wall -Wextra -Werror
  -I"$ROOT/kernel/include" -I"$OUT")
ASFLAGS=(-target x86_64-unknown-none-elf -fno-pie -mcmodel=small -Wall -Werror)
LDFLAGS=(-nostdlib -static -no-pie -z max-page-size=4096 -z noexecstack -T "$HERE/../lib/user.ld")
rm -f -- "$OUT/manifest.json"
python3 "$HERE/gen.py" "$OUT" "$@"
"$CC" "${ASFLAGS[@]}" -c "$HERE/../lib/crt0.S" -o "$OUT/crt0.o"
"$CC" "${CFLAGS[@]}" -c "$HERE/main.c" -o "$OUT/main.o"
"$LD" "${LDFLAGS[@]}" -o "$OUT/core.elf" "$OUT/crt0.o" "$OUT/main.o"
python3 "$ROOT/kernel/gate_elf.py" --mode user "$OUT/core.elf" > "$OUT/gate.log"
cat "$OUT/gate.log"
llvm-objdump -d --no-show-raw-insn "$OUT/core.elf" > "$OUT/disassembly.txt"
python3 "$HERE/manifest.py" "$OUT" "$CC" "$LD" \
  "${CFLAGS[@]}" -- "${ASFLAGS[@]}" -- "${LDFLAGS[@]}"
sha256sum "$OUT/core.elf"
