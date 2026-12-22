"""Recover observed instruction boundaries from the linked metal ELF.

Fail closed if code generation changes the instruction sequences that identify
an MMIO access or the fixed-work startup page. No PC search by raw substring.
"""
from dataclasses import dataclass
import hashlib
import re
import struct
import subprocess

from elf_image import elf_facts, read_elf_vaddr


@dataclass(frozen=True)
class Insn:
    pc: int
    raw: bytes
    asm: str

    @property
    def end(self):
        return self.pc + len(self.raw)


def require(test, why):
    if not test:
        raise ValueError(why)


def disassemble(path, data):
    text = subprocess.check_output(["llvm-objdump", "-d", str(path)], text=True)
    decoded = {}
    for line in text.splitlines():
        m = re.match(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2}\s+)+)(\S.*)", line)
        if m:
            pc, raw = int(m[1], 16), bytes.fromhex(m[2])
            asm = " ".join(m[3].split("#")[0].split())
            require(read_elf_vaddr(data, pc, len(raw)) == raw, f"bad bytes at {pc:#x}")
            decoded[pc] = Insn(pc, raw, asm)
    return decoded


def audit_start_page(code, syms):
    """Check every control transfer and every loop-counter definition."""
    start = syms["private_ist2_scrub_start"]
    end = syms["private_ist2_scrub_end"]
    require(code[-1].pc == end and code[-1].raw == b"\xc3", "startup page initialization must end with ret")
    require(code[-6].pc == start and code[-7].asm == "xorl %eax, %eax", "scrub ordering")
    for i, step in enumerate(code[-6:-1]):
        require(step.asm == f"movq $0x0, {0x1208fd8+8*i:#x}", "unexpected IST2 writer")
    loops = []
    count = len(code)
    for i, step in enumerate(code[:-1]):
        op = step.asm.split()[0]
        require(op in {"movq", "movl", "movb", "rep", "xorl", "andb", "leaq",
                       "subq", "sbbl", "cmpl", "negl", "incl", "jne"}
                and "%rsp" not in step.asm and "%rbp" not in step.asm,
                f"unexpected leaf instruction at {step.pc:#x}: {step.asm}")
        if op == "jne":
            require(step.raw[0] == 0x75 and len(step.raw) == 2, "expected short jne")
            target = step.end + int.from_bytes(step.raw[1:], "little", signed=True)
            j = next(k for k in range(i) if code[k].pc == target)
            bound = int(code[i-1].asm.split("$")[1].split(",")[0], 16)
            require(code[j-1].asm == "xorl %ecx, %ecx" and
                    code[i-1].asm == f"cmpl ${bound:#x}, %ecx" and
                    code[i-2].asm == "incl %ecx", "startup page branch must use public counter")
            for ins in code[j:i-2]:
                require(not re.search(r"%(?:r|e)?c[xhl]$", ins.asm) or ins.asm.startswith("cmpl "),
                        "unexpected loop-counter writer")
            loops.append(bound)
            count += (i-j+1)*(bound-1)
    require(loops == [6], "startup page loop bounds")
    reps = [i for i, x in enumerate(code) if x.asm.startswith("rep ")]
    require(len(reps) == 2 and all(code[i].raw == b"\xf3\x48\xab" for i in reps)
            and code[reps[0]-1].asm == "movl $0x200, %ecx"
            and code[reps[1]-2].asm == "movl $0x800, %ecx"
            and code[reps[1]-1].asm == "xorl %eax, %eax", "startup page REP bounds")
    return dict(loop_iterations=loops, rep_qwords=[512, 2048],
                instructions_including_ret=count, steps_expanding_rep=count+(512-1)+(2048-1))


def kernel_link_map(path):
    data = path.read_bytes()
    elf = elf_facts(data)
    syms = {s["key"]: s["va"] for s in elf["symbols"]}
    sizes = {s["key"]: s["size"] for s in elf["symbols"]}
    syms["__load_end"], syms["__bss_end"] = struct.unpack("<II", read_elf_vaddr(data, 0x200014, 8))
    decoded = disassemble(path, data)
    sites = {}

    def body(name):
        pc = syms[name]
        end = pc + sizes[name]
        code = []
        while pc < end:
            code.append(decoded[pc])
            pc = code[-1].end
        require(pc == end and code, f"incomplete disassembly of {name}")
        return code

    def unique(name, pattern):
        found = [x for x in body(name) if re.fullmatch(pattern, x.asm)]
        require(len(found) == 1, f"{name}: expected one {pattern}, got {len(found)}")
        return found[0]

    def call(fn, callee):
        x = unique(fn, rf"callq 0x[0-9a-f]+ <{callee}>")
        require(x.raw[0] == 0xe8 and x.end + struct.unpack("<i", x.raw[1:])[0] == syms[callee],
                f"unexpected call target for {fn} -> {callee}")
        return x

    def mark(name, step):
        sites[name] = step.pc

    # Verify both the address materialization and the actual memory operand.
    for name, fn, addr in [("tx", "sys_net_tx", 0xa8001040),
                           ("rx", "sys_net_rx", 0xa8001044),
                           ("admin", "admin_submit", 0xa800002c)]:
        setup = unique(fn, rf"movl \${addr:#x}, %e[a-z]+")
        store = decoded[setup.end]
        reg = setup.asm.split()[-1].replace("%e", "%r")
        require(re.fullmatch(r"movl %e[a-z]+, " + re.escape(f"({reg})"), store.asm),
                f"{name} doorbell register mismatch")
        mark(name + "_doorbell_write", store)
    unique("nic_init", r"movl \$0xa8000040, %r14d")
    mark("boot_rx_doorbell_write", unique("nic_init", r"movl %eax, 0x1004\(%r14\)"))
    for name, fn, target in [
        ("tx_filter", "sys_net_tx", "eth_filter_check"),
        ("tx_copy", "sys_net_tx", "copy_from_user"),
        ("tx_budget", "sys_net_tx", "tx_budget_charge"),
        ("rx_filter", "sys_net_rx", "eth_ingress_check"),
        ("rx_copy", "sys_net_rx", "copy_to_user"),
        ("start_page", "boot_roles", "initialize_start_page"),
        ("kernel_main", "long_entry", "kernel_main"),
        ("prepare", "long_entry", "metal_prepare"),
        ("boot_report", "nic_init", "metal_boot_report")]:
        ins = call(fn, target)
        mark(name + "_call", ins)
        mark(name + "_return", decoded[ins.end])
    require(sites["kernel_main_return"] == syms["boot_halt"], "boot return PC")
    for key in ("frames", "bytes"):
        dest = syms["tx_used_" + key]
        stores = [x for x in body("tx_budget_charge") if x.raw[:2] == b"\x48\x89" and
                  "(%rip)" in x.asm and x.end + struct.unpack("<i", x.raw[-4:])[0] == dest]
        require(len(stores) == 1, f"missing budget store for {key}")
        mark(f"tx_charge_{key}_write", stores[0])
    sites["boot_report_entry"] = syms["metal_boot_report"]
    unique("ready", r"movl \$0xea600005, %edx")
    poll = unique("ready", r"movzbl \(%rdx\), %\w+")
    mark("uart_poll_load", poll)
    mark("uart_poll_next", decoded[poll.end])
    report = body("metal_boot_report")
    waits = [i for i, x in enumerate(report) if x.asm.endswith(" <ready>")]
    require([report[i-1].asm for i in waits] ==
            ["movl $0x40, %edi", "movl $0x20, %edi", "movl $0x40, %edi"], "UART wait sequence")
    unique("metal_boot_report", r"movl \$0xea600003, %r13d")
    stores = [x for x in report if x.asm.startswith("movb ") and x.asm.endswith("(%r13)")]
    require(len(stores) == 9 and stores[-1].asm == "movb %al, -0x3(%r13)", "UART TX store")
    mark("uart_tx_ready_call", report[waits[1]])
    mark("uart_tx_write", stores[-1])
    mark("tss_ist2_write", unique("long_entry", r"movq \$0x1209000, 0x120202c"))
    mark("idt_ist2_write", unique("long_entry", r"movb \$0x2, 0x1201024"))
    mark("permanent_lidt", unique("long_entry", r"lidtq .*"))
    require(sites["tss_ist2_write"] < sites["idt_ist2_write"] < sites["permanent_lidt"]
            and body("isr_stub_2") == [Insn(0x207290, b"\x48\xcf", "iretq")], "NMI setup")
    startup = body("initialize_start_page")
    audit = audit_start_page(startup, syms)
    for i, x in enumerate(startup[-6:-1]):
        mark(f"private_ist2_store_{i}", x)
    require(sizes["metal_nic.online"] == 4 and syms["metal_nic.online"] == syms["metal_nic"]+24
            and sizes["metal_nic"] == 48, "NIC state shape")
    instructions = {k: {"bytes": decoded[v].raw.hex(), "asm": decoded[v].asm,
                        "next": hex(decoded[v].end)} for k, v in sites.items()}
    return {"schema": "KernelLinkMap", "elf": path.name, "sha256": hashlib.sha256(data).hexdigest(),
            "segments": elf["segments"], "symbols": {k: hex(v) for k, v in syms.items()},
            "sizes": sizes, "sites": {k: hex(v) for k, v in sites.items()},
            "instructions": instructions, "start_page": audit}
