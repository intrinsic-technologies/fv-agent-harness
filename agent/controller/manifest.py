"""Check the actual guest image against ValidUserElf and record build evidence."""
from pathlib import Path
import json
import platform
import re
import struct
import subprocess
import sys

from gen import AGENT, HERE, INSTRUCTIONS, TOOLS, WIRE, contract, digest

ROOT = AGENT.parent


def require(ok, what):
    if not ok:
        raise SystemExit("guest image check failed: " + what)


def image(data):
    # proofs/Kernel/Spec/Elf.lean, ValidUserElf. The file bound excludes BSS.
    require(64 <= len(data) <= 0x180000, "file size")
    require(data[:6] == b"\x7fELF\x02\x01", "ELF magic, class or byte order")
    kind, machine, _, entry, ph, sh, _, _, stride, count, shsize, nsec, strings = \
        struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
    require((kind, machine, stride) == (2, 62, 56), "ET_EXEC x86-64")
    require(1 <= count <= 16 and ph + count * stride <= len(data), "program headers")
    loads = []
    for i in range(count):
        typ, flags, off, addr, _, disk, mem, _ = struct.unpack_from("<II6Q", data, ph + stride*i)
        require(typ not in (2, 3), "dynamic segment or interpreter")
        if typ == 1:
            require(mem and disk <= mem and off + disk <= len(data), "load range")
            require(0x100000000 <= addr and addr + mem <= 0x102000000, "user memory extent")
            require(not (flags & 2) or not disk, "initialized writable segment")
            loads.append(dict(address=addr, offset=off, file_bytes=disk, memory_bytes=mem,
                              flags=flags))
    require(entry == 0x100000000, "CRT base")
    require(any(p["address"] <= entry < p["address"] + p["memory_bytes"] and p["flags"] & 1
                for p in loads), "entry point")
    sections = [struct.unpack_from("<II4QII2Q", data, sh + i*shsize) for i in range(nsec)]
    start = sections[strings][4]
    sizes = {data[start+s[0]:].split(b"\0", 1)[0].decode(): s[5] for s in sections if s[0]}
    end = max(p["address"] + p["memory_bytes"] for p in loads)
    return dict(valid_user_elf=True, entry=entry, end_exclusive=end, extent=end-0x100000000,
                segments=loads, sections=sizes, **digest(data))


def command(*args):
    return subprocess.check_output(args, text=True).strip()


def version(tool):
    lines = command(tool, "--version").splitlines()
    return next(line for line in lines if re.search(r"\d+\.\d+", line))


def review(out, elf, meta, constants):
    symbols = {}
    for line in command("llvm-nm", "-S", out / "core.elf").splitlines():
        address, size, kind, name = line.split()
        symbols[name] = (int(address, 16), int(size, 16), kind)
    for name, limit in (("request", "REQUEST_MAX"), ("reply", "REPLY_MAX"),
                        ("result", "RESULT_MAX"), ("header", "HEADER")):
        require(symbols[name][1:] == (constants[limit], "b"), name + " BSS")
    seen_bytes = constants["CALL_CAPACITY"] * (constants["ID_MAX"] + 1)
    require(symbols["ids"][1:] == (seen_bytes, "b"), "ID storage")
    # Match the pinned bytes to the actual read-only constants, excluding C terminators.
    def blob(name):
        address, size, _ = symbols[name]
        for ph in elf["segments"]:
            offset = address - ph["address"]
            if 0 <= offset and offset + size <= ph["file_bytes"]:
                i = ph["offset"] + offset
                return (out / "core.elf").read_bytes()[i:i+size-1]
        raise SystemExit("missing configuration bytes")
    initial, suffix = blob("core_initial"), blob("core_suffix")
    require(digest(initial + suffix) == meta["initial_request"]
            and digest(suffix) == meta["suffix"]
            and len(initial) + len(suffix) <= constants["REQUEST_MAX"], "compiled request")
    require(digest((out / "core_config.h").read_bytes()) == meta["header"], "pinned header")
    counts, sites, targets = {}, [], set()
    for row in (out / "disassembly.txt").read_text().splitlines():
        if f := re.match(r"^[0-9a-f]+ <(.+)>:", row):
            fn = f[1]
            counts[fn] = 0
            previous = ""
        if not (m := re.match(r"^([0-9a-f]+):\s+(\S+)\s*(.*)$", row)):
            continue
        addr, op, operands = m.groups()
        counts[fn] += 1
        require(not re.search(r"%(?:[xyz]?mm\d+|st\b|k\d+)", operands)
                and not op.startswith(("v", "rdrand", "rdseed", "rdtsc", "cpuid",
                                       "emms", "ldmxcsr", "stmxcsr")), "SIMD, clock or randomness")
        if op.startswith(("call", "jmp")):
            require(not operands.startswith("*"), "indirect control transfer")
            if op.startswith("call"):
                targets.add(operands.split("<")[1].split(">")[0])
        if op == "syscall":
            number = {"xorl %eax, %eax": 0, "movl $0x1, %eax": 1, "movl $0x19, %eax": 25}
            require(previous in number, "unrecognized syscall selector")
            sites.append(dict(function=fn, address="0x"+addr, number=number[previous]))
        if not (op == "movq" and operands.endswith(", %rdi")):
            previous = op + " " + operands.partition("#")[0].strip()
    require(set(counts) <= {"_start", "main", "transfer", "parse", "remember", "text",
                            "append", "record", "escape", "send_frame", "receive", "le32"}
            and targets <= counts.keys(), "unexpected helper")
    require([(s["function"], s["number"]) for s in sites] ==
            [("_start", 25), ("transfer", 0), ("transfer", 1)], "syscall sites")
    gate = (out / "gate.log").read_text()
    require("PASS (0 violations)" in gate and f"{sum(counts.values())} total insns" in gate,
            "gate count")
    checks = dict(instructions=sum(counts.values()), per_function=counts, syscall_sites=sites,
                  call_targets=sorted(targets), gate="PASS (user)")
    return checks


def main():
    out = Path(sys.argv[1])
    cc, ld = sys.argv[2:4]
    args = sys.argv[4:]
    cflags, rest = args[:args.index("--")], args[args.index("--")+1:]
    asmflags, ldflags = rest[:rest.index("--")], rest[rest.index("--")+1:]
    meta = json.loads((out / "config.json").read_text())
    constants, tools = contract()
    elf = image((out / "core.elf").read_bytes())
    checks = review(out, elf, meta, constants)
    sources = [WIRE, AGENT / "common/core_text.h", INSTRUCTIONS, TOOLS,
               HERE / "gen.py", HERE / "build.sh", HERE / "main.c",
               AGENT / "lib/sys.h", AGENT / "lib/crt0.S", AGENT / "lib/user.ld",
               ROOT / "kernel/include/abi.h", ROOT / "kernel/gate_elf.py", Path(__file__).resolve()]
    info = dict(version=constants["VERSION"], wire=constants, tools=tools, config=meta, elf=elf,
                checks=checks, flags=dict(c=cflags, asm=asmflags, link=ldflags),
                source_sha256={str(p.relative_to(ROOT)): digest(p.read_bytes())["sha256"]
                               for p in sources},
                versions={"python": platform.python_version(), **{
                    tool: version(tool)
                    for tool in (cc, ld, "llvm-nm", "llvm-objdump", "objdump")}})
    (out / "manifest.json").write_text(json.dumps(info, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
