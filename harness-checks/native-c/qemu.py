#!/usr/bin/env python3
"""Run a stock or custom controller and pinned tools with an offline service in QEMU."""
from contextlib import contextmanager
import argparse
import hashlib
import json
from pathlib import Path
import socket
import struct
import subprocess
import sys
import tempfile
import time
import tomllib

from history import custom_controller, replay
from fixture import CALLS, COMPILER, DENIAL_PATH, PROGRAM, ROOT, TOKEN_PATH, build, check, verify

sys.path.insert(0, str(ROOT / "harness-checks"))
from check_images import program_pins

KERNEL = ROOT / "kernel/artifacts/kernel-aws-metal.elf"


def symbols(path):
    result = subprocess.check_output(["nm", "--defined-only", path], text=True)
    return {name: int(addr, 16) for addr, _, name in map(str.split, result.splitlines())}


class Debugger:
    """Small client of the QEMU GDB remote protocol over a private socket."""
    def __init__(self, sock):
        self.sock = sock
        self.command("qSupported:multiprocess+;xmlRegisters=i386")
        self.command("qXfer:features:read:target.xml:0,fff")
        self.command("?")

    def send(self, command):
        data = command.encode()
        self.sock.sendall(b"$" + data + b"#%02x" % (sum(data) & 255))

    def command(self, command):
        self.send(command)
        packet = bytearray()
        while b"#" not in packet:
            chunk = self.sock.recv(8192)
            check(chunk, "QEMU stopped responding")
            packet += chunk
        while len(packet) < packet.index(b"#") + 3:
            chunk = self.sock.recv(2)
            check(chunk, "truncated QEMU packet")
            packet += chunk
        payload = packet[2:-3]
        check(packet[:2] == b"+$" and sum(payload) & 255 == int(packet[-2:], 16),
              f"bad QEMU packet for {command}")
        self.sock.sendall(b"+")
        return payload.decode()

    def read(self, addr, length):
        result = bytearray()
        while len(result) < length:
            n = min(length - len(result), 1024)
            data = self.command(f"m{addr + len(result):x},{n:x}")
            check(len(data) == 2*n, f"cannot read guest address {addr + len(result):#x}")
            result.extend(bytes.fromhex(data))
        return bytes(result)

    def reg(self, index):
        data = self.command(f"p{index:x}")
        check(len(data) == 16, f"cannot read register {index} ({data!r})")
        return int.from_bytes(bytes.fromhex(data), "little")

    def bp(self, addr, enable=True):
        op = "Z" if enable else "z"
        check(self.command(f"{op}1,{addr:x},1") == "OK", f"breakpoint at {addr:#x} failed")

    def resume(self, step=False):
        stop = self.command("s" if step else "c")
        check(stop.startswith(("T05", "S05")), f"unexpected QEMU stop {stop}")
        return self.reg(16)

    def step_over(self, addr):
        self.bp(addr, False)
        self.resume(step=True)
        self.bp(addr)


@contextmanager
def machine(tools, core, edition, scenario):
    with tempfile.TemporaryDirectory(prefix="fv-native-c-") as directory:
        tmp = Path(directory)
        service = build(tmp, edition, scenario)
        modules = [service.name, tools, "api_token", core]
        # QEMU Multiboot prefixes -append with the -kernel argument.
        token = "tsc_mhz=2900"
        (tmp / token).symlink_to(KERNEL)
        (tmp / "api_token").write_bytes(b"\0")
        host, guest = socket.socketpair()
        with host, guest:
            host.settimeout(60)
            # Leave the PCI apertures clear while providing the required high
            # RAM range [4 GiB, 256 GiB). Allocate host pages on first touch.
            cmd = ["qemu-system-x86_64", "-accel", "tcg", "-cpu", "max,phys-bits=46",
                   "-machine", "pc,max-ram-below-4g=2G,memory-backend=ram",
                   "-object", "memory-backend-ram,id=ram,size=254G,reserve=off", "-m", "254G",
                   "-nodefaults", "-display", "none", "-serial", "none", "-monitor", "none",
                   "-nic", "none", "-no-reboot", "-S",
                   "-chardev", f"socket,id=dbg,fd={guest.fileno()}", "-gdb", "chardev:dbg",
                   "-kernel", token, "-append", "seed=" + "0"*64,
                   "-initrd", ",".join(map(str, modules))]
            with subprocess.Popen(cmd, cwd=tmp, pass_fds=[guest.fileno()]) as proc:
                guest.close()
                try:
                    debugger = Debugger(host)
                    yield debugger, symbols(service)
                    # At a successful stop, ask QEMU to quit over the private
                    # socket. It closes the connection as it shuts down.
                    debugger.send("qRcmd," + b"quit".hex())
                    proc.wait(3)
                finally:
                    if proc.poll() is None:
                        proc.kill()


class PCI:
    """Model only config-space accesses. The unimplemented ENA MMIO stays offline."""
    def __init__(self):
        self.address = 0
        self.config = {
            0x2e08: {0: 0xbec21d0f, 4: 6, 8: 0x06040000, 12: 0x10000,
                     0x18: 0x30302e, 0x20: 0xa810a800, 0x24: 0xfdf1fd01,
                     0x28: 0x22ff, 0x2c: 0x22ff},
            0x3000: {0: 0xec201d0f, 4: 0, 8: 0x02000000, 12: 0,
                     0x10: 0, 0x14: 0, 0x18: 12, 0x1c: 0, 0x20: 0, 0x24: 0},
            0xc100: {0: 0x82501d0f, 4: 2, 8: 0x07000300, 12: 0, 0x10: 0xea600000},
        }
        self.bars = (0xffffe000, 0xffffe000, 0xffc00000, 0xffffffff, 0, 0)

    def io(self, d, op):
        port = d.reg(3) & 0xffff  # RDX after the port I/O instruction
        if port == 0xcf8 and op == "outl":
            self.address = d.reg(0)
            return
        check(port == 0xcfc and self.address & 0x80000000, "unexpected PCI config port")
        bdf = (self.address >> 8) & 0xffff
        offset = self.address & 0xff
        if op == "inl":
            value = self.config.get(bdf, {}).get(offset, 0xffffffff)
            # The only register writes in this test substitute these input values
            # at arch_inl's RET. The kernel itself executes every PCI check.
            check(d.command("P0=" + struct.pack("<Q", value).hex()) == "OK", "PCI input failed")
        elif bdf == 0x3000 and offset == 4 and op == "outw":
            self.config[bdf][offset] = d.reg(0) & 0xffff
        else:
            check(bdf == 0x3000 and op == "outl" and offset in range(0x10, 0x28, 4),
                  "unexpected PCI register write")
            mask = self.bars[(offset - 0x10) // 4]
            self.config[bdf][offset] = (d.reg(0) & mask) | (12 if offset == 0x18 else 0)


def boot(d, k):
    pci = PCI()
    # Offsets of the RETs in the pinned kernel's arch/arch.S I/O helpers.
    ports = {k["arch_inl"] + 3: "inl", k["arch_outl"] + 5: "outl",
             k["arch_outw"] + 6: "outw"}
    for addr in ports:
        d.bp(addr)
    for name in ("kernel_fault_halt", "kernel_panic", "kernel_start_user"):
        d.bp(k[name])
    while True:
        addr = d.resume()
        if addr not in ports:
            check(addr == k["kernel_start_user"], f"kernel stopped at {addr:#x} during boot")
            break
        pci.io(d, ports[addr])
        d.step_over(addr)
    for addr in ports:
        d.bp(addr, False)
    d.bp(k["kernel_start_user"], False)
    check(d.read(k["metal_nic.online"], 4) == bytes(4), "expected NIC offline")
    print("Guest booted with emulated PCI configuration and offline NIC.", flush=True)


def c_string(d, ptr):
    data = bytearray()
    while len(data) < 256:
        chunk = d.read(ptr, min(64, 4096 - ptr % 4096))
        data.extend(chunk.partition(b"\0")[0])
        if 0 in chunk:
            return data.decode()
        ptr += len(chunk)
    raise RuntimeError("unterminated pathname")


def write_payload(d, nr):
    ptr, count = d.reg(4), d.reg(3)
    if nr == 1:  # write
        check(count <= 4096, "unexpectedly large write")
        return d.read(ptr, count)
    # writev
    check(count <= 64, "bad iovec count")
    vectors = list(struct.iter_unpack("<QQ", d.read(ptr, 16 * count)))
    check(sum(n for _, n in vectors) <= 4096, "unexpectedly large writev")
    return b"".join(d.read(base, n) for base, n in vectors if n)


def check_kernel_result(d, k, handler, path, expected):
    """Follow a nonblocking call from SYSCALL to its kernel handler and back."""
    d.bp(k[handler])
    d.step_over(k["syscall_entry"])
    check(d.resume() == k[handler], f"did not reach {handler}")
    d.bp(k[handler], False)
    # On entry to sys_stat/sys_open, RSI is the pathname and [RSP] the return PC.
    check(c_string(d, d.reg(4)) == path, f"unexpected path in {handler}")
    ret = int.from_bytes(d.read(d.reg(7), 8), "little")
    d.bp(ret)
    check(d.resume() == ret, f"did not return from {handler}")
    d.bp(ret, False)
    result = struct.unpack("<q", struct.pack("<Q", d.reg(0)))[0]
    check(result == expected, f"{handler}({path}) returned {result}, expected {expected}")
    print(f"  {handler}({path}) returned {result}", flush=True)


def read_request(d, service):
    size = int.from_bytes(d.read(service["request_size"], 4), "little")
    check(0 < size <= 2097152, "bad service request size")
    return d.read(service["request"], size)


def execute(d, k, service, edition, scenario, transcript):
    # The controller and tools use the same virtual addresses as the service.
    # Inspect the request only in slot 0's own address space, before it exits.
    for sym in ("syscall_entry", "image_commit", "fault_dispatch", "idle_poll_head"):
        d.bp(k[sym])
    children = []
    commands = bytearray()
    history = None
    path = None
    exited = set()
    images, stdout, stderr = [], bytearray(), bytearray()
    missing = denied = False
    deadline = time.monotonic() + 60
    while True:
        check(time.monotonic() < deadline, "timeout during guest test")
        pc = d.resume()
        slot = int.from_bytes(d.read(k["cur_slot"], 4), "little")
        if pc == k["idle_poll_head"]:
            check(exited == {0, 1, 2}, "guest became idle before all roles exited")
            if edition == "extended":
                check(missing and denied, "missing source check or kernel denial")
            return history, children, commands
        if pc == k["fault_dispatch"]:
            tf = struct.unpack("<22Q", d.read(d.reg(5), 176))
            raise RuntimeError(f"slot {slot} fault {tf[15]} at {tf[17]:#x}, code {tf[16]:#x}, "
                               f"RSP {tf[20]:#x}, RAX {tf[14]:#x}")
        if pc == k["image_commit"]:
            check(slot >= 3 and path, f"unexpected exec in slot {slot}")
            images.append(path)
            print(f"  slot {slot} loading {path}", flush=True)
            path = None
        else:
            check(pc == k["syscall_entry"], f"kernel halted at {pc:#x}")
            nr = d.reg(0)
            if edition == "extended":
                if slot == 1 and nr == 8:  # SYS_STAT before creating the source
                    check_kernel_result(d, k, "sys_stat", DENIAL_PATH, -2)
                    missing = True
                    continue
                if slot == 1 and nr == 4 and c_string(d, d.reg(5)) == DENIAL_PATH:
                    check(missing, "refusing to overwrite an existing source file")
                if slot >= 3 and images == [COMPILER, PROGRAM]:
                    # Only the generated probe is constrained here. TinyCC itself
                    # reads its inputs and sets the executable bit on the output.
                    check(nr not in (0, 2, 10, 36), "unexpected read or chmod by the probe")
                    if nr == 4:  # SYS_OPEN, O_RDONLY with optional musl O_LARGEFILE
                        check(not denied and d.reg(4) in (0, 0x8000), "unexpected open or retry")
                        check_kernel_result(d, k, "sys_open", TOKEN_PATH, -13)
                        denied = True
                        continue
            if nr == 23:  # SYS_EXECVE
                path = c_string(d, d.reg(5))
            if transcript is not None and slot == 0 and nr == 1 and d.reg(5) == 1:
                # Each scripted reply fits in one pipe write. At this syscall
                # the offline service has read the complete preceding request.
                transcript.append((read_request(d, service), write_payload(d, nr)))
            if slot == 2 and nr in (1, 3) and d.reg(5) == 3:  # CORE_COMMAND_FD
                commands.extend(write_payload(d, nr))
            if slot >= 3 and nr in (1, 3) and d.reg(5) in (1, 2):
                data = write_payload(d, nr)
                stream, output = ("stdout", stdout) if d.reg(5) == 1 else ("stderr", stderr)
                output.extend(data)
                print(f"  slot {slot} {stream} {data!r}", flush=True)
            if nr == 25:  # SYS_EXIT_GROUP
                status = d.reg(5) & 255
                print(f"  slot {slot} exit {status}", flush=True)
                if slot >= 3:
                    children.append((images, status, bytes(stdout), bytes(stderr)))
                    images, stdout, stderr = [], bytearray(), bytearray()
                else:
                    expected = 1 if slot == 2 and scenario == "duplicate" else 0  # BAD
                    check(status == expected, f"role {slot} exited {status}, expected {expected}")
                    exited.add(slot)
                    if slot == 0:
                        history = json.loads(read_request(d, service))
        d.step_over(pc)


def pinned_images(out, edition):
    pins = tomllib.loads((ROOT / "PINS.toml").read_text())
    kernel_hash = hashlib.sha256(KERNEL.read_bytes()).hexdigest()
    check(kernel_hash == pins["artifacts"]["kernel_elf_sha256"], "kernel pin mismatch")
    print(f"{kernel_hash}  {KERNEL.name}")
    programs = out.resolve() / edition
    check("," not in str(programs), f"comma in Multiboot module path {programs}")
    expected = program_pins(ROOT, edition)
    for name in ("tools.elf", "core.elf"):
        path = programs / name
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        check(expected[name] == digest, f"{path} pin mismatch, got {digest}")
        print(f"{digest}  {edition}/{name}")
    return programs / "tools.elf", programs / "core.elf"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="output directory of bash agent/build.sh OUT")
    parser.add_argument("--edition", choices=CALLS, default="compact")
    parser.add_argument("--scenario", choices=("default", "long", "duplicate"), default="default",
                        help="extend the prime-counting script with additional tool batches")
    parser.add_argument("--custom-task", action="store_true",
                        help="generate a UTF-8 task and replay the guest exchanges through history.c")
    parser.add_argument("--history", type=Path, help="save the controller's last request as JSON")
    args = parser.parse_args()
    if args.edition != "compact" and args.scenario != "default":
        parser.error("long and duplicate scenarios require --edition compact")
    tools, core = pinned_images(args.out, args.edition)
    kernel = symbols(KERNEL)
    with tempfile.TemporaryDirectory(prefix="fv-task-") as directory:
        tmp = Path(directory)
        transcript = None
        if args.custom_task:
            core, initial = custom_controller(tmp, args.edition, core.read_bytes())
            print(f"{hashlib.sha256(core.read_bytes()).hexdigest()}  custom/core.elf")
            transcript = []
        with machine(tools, core, args.edition, args.scenario) as (d, service):
            boot(d, kernel)
            history, children, commands = execute(d, kernel, service, args.edition, args.scenario, transcript)
        verify(history, children, commands, args.edition, args.scenario)
        if args.custom_task:
            replay(tmp, initial, transcript, history, args.edition, args.scenario)
    if args.history:
        args.history.write_text(json.dumps(history, indent=2) + "\n")
    if args.edition == "extended":
        print("PASS one read-only token open denied with EACCES, stderr and exit 1")
    elif args.scenario == "long":
        print("PASS 25 tool turns, 137 distinct calls and a final message")
    elif args.scenario == "duplicate":
        print("PASS repeated call_0 rejected after 137 calls, no commands from rejected batch")
    else:
        print("PASS guest write/read, native sieve, syntax error, exit 7 and recovery")


if __name__ == "__main__":
    main()
