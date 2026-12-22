#!/usr/bin/env python3
"""ELF instruction and structure gate for the ring-0 kernel and the ring-3 user programs."""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

# Unmodeled x86-64 extensions forbidden in BOTH ring-0 and modeled x86-64-v1 user programs
UNMODELED_MNEMONICS = {
    "popcnt", "mulx", "adcx", "adox", "rdrand", "rdseed", "rdtscp",
    "lzcnt", "tzcnt", "andn", "bextr", "blsi", "blsmsk", "blsr",
    "bzhi", "pdep", "pext", "rorx", "sarx", "shlx", "shrx",
    "endbr64", "endbr32", "cet", "xsave", "xrstor", "xsaveopt", "xgetbv",
    "rdpid", "rdfsbase", "rdgsbase", "wrfsbase", "wrgsbase",
}

# Floating-point / SSE / AVX prefixes forbidden in pure-GPR ring-0 C functions (except trap.S FXSAVE/FXRSTOR)
SSE_AVX_RE = re.compile(r"^(?:v[a-z]|movap|movup|movdp|movdq|movss|movsd|addp|adds|subp|subs|mulp|muls|divp|divs|pxor|por|pand|punpck|pshuf|cvt|ucomi|comi|f[a-z])")

# Indirect jump/call pattern (forbidden in flat C ring-0 code)
INDIRECT_BRANCH_RE = re.compile(r"^(?:call[lq]?|jmp[lq]?)\s+\*")

INSN_RE = re.compile(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2}\s)+)\s*([a-zA-Z0-9_.]+)(?:\s+(.*))?$")
FUNC_RE = re.compile(r"^([0-9a-f]+)\s+<([^>]+)>:$")
SECTION_RE = re.compile(r"^Disassembly of section (\S+):$")

# x86-64 legacy prefix bytes (groups 1-4). They precede REX and the opcode in any order.
LEGACY_PREFIXES = frozenset({0xF0, 0xF2, 0xF3, 0x2E, 0x36, 0x3E, 0x26, 0x64, 0x65, 0x66, 0x67})
SEG_OVERRIDE_FS_GS = {0x64: "FS", 0x65: "GS"}
# Textual backstop for the AT&T operand form (`%fs:0x28`, `%gs:(%rax)`).
FS_GS_OPERAND_RE = re.compile(r"%[fg]s:")


def is_kernel_text_section(section: str) -> bool:
    """Kernel `.text` and every `.text.*` output section."""
    return section == ".text" or section.startswith(".text.")


def fs_gs_override(raw: list[int]) -> str | None:
    """Return "FS"/"GS" if the instruction's legacy-prefix run contains 0x64/0x65.

    Ring 3 controls the FS/GS selector and (via `arch_prctl`) the FS/GS
    base, and that state persists across SYSCALL / trap entry into ring 0 (no SWAPGS by
    design). A kernel instruction with an FS:/GS: override therefore addresses memory at a
    user-chosen base, so kernel `.text` must contain none.
    """
    for b in raw:
        if b not in LEGACY_PREFIXES:
            return None
        if b in SEG_OVERRIDE_FS_GS:
            return SEG_OVERRIDE_FS_GS[b]
    return None


def check_elf(elf: Path, mode: str, max_fn_insns: int | None, allow_fxsave_funcs: set[str]) -> int:
    # ELF64 also contains a protected-mode prefix. Decode its far jump
    # and address operands in their actual mode, then check both streams.
    raw = subprocess.check_output(["llvm-objdump", "-d", str(elf)], text=True)
    if mode == "ring0" and "Disassembly of section .boot32:" in raw:
        boot = subprocess.check_output(
            ["llvm-objdump", "-d", "--triple=i386", "-j", ".boot32", str(elf)], text=True)
        raw = re.sub(r"(?ms)^Disassembly of section \.boot32:.*?(?=^Disassembly of section |\Z)",
                     lambda _: boot + "\n", raw)
    errors: list[str] = []
    cur_fn = "<unknown>"
    cur_section = "<unknown>"
    fn_counts: dict[str, int] = {}
    total_insns = 0
    seg_checked: dict[str, int] = {}

    for line in raw.splitlines():
        sm = SECTION_RE.match(line.strip())
        if sm:
            cur_section = sm.group(1)
            continue
        fm = FUNC_RE.match(line.strip())
        if fm:
            cur_fn = fm.group(2)
            fn_counts.setdefault(cur_fn, 0)
            continue
        im = INSN_RE.match(line)
        if not im:
            continue
        addr, raw_bytes, mnem, ops = im.groups()
        mnem_l = mnem.lower()
        ops_s = (ops or "").strip()
        full = f"{mnem_l} {ops_s}".strip()
        fn_counts[cur_fn] = fn_counts.get(cur_fn, 0) + 1
        total_insns += 1

        # Strip lock/rep prefixes
        base_mnem = mnem_l
        if base_mnem in ("lock", "rep", "repe", "repz", "repne", "repnz") and ops_s:
            base_mnem = ops_s.split()[0].lower()

        if base_mnem in UNMODELED_MNEMONICS:
            errors.append(f"{cur_fn} @ 0x{addr}: forbidden unmodeled mnemonic '{full}'")

        if mode == "ring0":
            if base_mnem in ("fxsave", "fxsave64", "fxrstor", "fxrstor64"):
                if cur_fn not in allow_fxsave_funcs:
                    errors.append(f"{cur_fn} @ 0x{addr}: '{full}' only allowed in trap/ctx funcs")
            elif SSE_AVX_RE.match(base_mnem) and base_mnem not in ("fnop",):
                errors.append(f"{cur_fn} @ 0x{addr}: forbidden FP/SSE/AVX in ring-0 C: '{full}'")
            if INDIRECT_BRANCH_RE.match(full):
                errors.append(f"{cur_fn} @ 0x{addr}: forbidden indirect branch/jump-table: '{full}'")
            if "swapgs" in base_mnem:
                errors.append(f"{cur_fn} @ 0x{addr}: forbidden SWAPGS")
            if is_kernel_text_section(cur_section):
                seg_checked[cur_section] = seg_checked.get(cur_section, 0) + 1
                seg = fs_gs_override([int(b, 16) for b in raw_bytes.split()])
                if seg is None and FS_GS_OPERAND_RE.search(ops_s):
                    seg = "FS/GS operand"
                if seg is not None:
                    errors.append(
                        f"{cur_fn} @ 0x{addr} [{cur_section}]: forbidden {seg} segment override "
                        f"(user-controlled FS/GS base persists into ring 0): "
                        f"'{raw_bytes.strip()}' {full}"
                    )

    if max_fn_insns is not None:
        for fn, cnt in sorted(fn_counts.items()):
            if cnt > max_fn_insns:
                errors.append(f"{fn}: {cnt} insns exceeds budget {max_fn_insns}")

    print(f"gate_elf.py ({mode}): {elf.name}: {len(fn_counts)} funcs, {total_insns} total insns")
    if mode == "ring0":
        if not seg_checked:
            errors.append("no kernel .text/.text.* instructions found for the FS:/GS: prefix check")
        scanned = ", ".join(f"{sec}={n}" for sec, n in sorted(seg_checked.items()))
        print(f"  FS:/GS: segment-override check: {sum(seg_checked.values())} insns scanned ({scanned})")
    for fn, cnt in sorted(fn_counts.items()):
        print(f"  {fn}: {cnt} insns")
    if errors:
        for e in errors:
            print(f"ELF GATE ERROR: {e}", file=sys.stderr)
        return 1
    print("gate_elf.py: PASS (0 violations)")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("elf", type=Path)
    ap.add_argument("--mode", choices=("ring0", "user"), default="ring0")
    ap.add_argument("--max-fn-insns", type=int, default=None)
    ap.add_argument("--allow-fxsave", action="append", default=["ctx_save_fp", "ctx_restore_fp"])
    args = ap.parse_args()
    return check_elf(args.elf, args.mode, args.max_fn_insns, set(args.allow_fxsave))


if __name__ == "__main__":
    raise SystemExit(main())
