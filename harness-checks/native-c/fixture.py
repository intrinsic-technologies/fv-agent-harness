"""Scripted replies from an offline service and checks on the controller history."""
import json
from pathlib import Path
import re
import struct
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PATH = "/work/primes.c"
SIEVE = (HERE / "primes.c").read_text()
BROKEN = "int main(void) { return 1 + ; }\n"
NONZERO = '#include <stdio.h>\nint main(void) { printf("exit test\\n"); return 7; }\n'
DENIAL_PATH = "/work/denial.c"
TOKEN_PATH = "/secret/api_token"
COMPILER = "/work/bin/tinycc"
PROGRAM = "/work/.cc/last.elf"
TAGS = {"read_file": 1, "write_file": 2, "stat": 3, "run": 6}
SIEVE_CALLS = [
    ("write_file", dict(path=PATH, content=SIEVE)),
    ("read_file", dict(path=PATH)),
    ("run", dict(path=PATH)),
    ("write_file", dict(path=PATH, content=BROKEN)),
    ("run", dict(path=PATH)),
    ("write_file", dict(path=PATH, content=NONZERO)),
    ("run", dict(path=PATH)),
    ("write_file", dict(path=PATH, content=SIEVE)),
    ("run", dict(path=PATH)),
]
DENIAL_CALLS = [
    ("stat", dict(path=DENIAL_PATH)),
    ("write_file", dict(path=DENIAL_PATH, content=(HERE / "denial.c").read_text())),
    ("run", dict(path=DENIAL_PATH)),
]
CALLS = {"compact": SIEVE_CALLS, "extended": DENIAL_CALLS}


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def batches(edition, scenario):
    for call in CALLS[edition]:
        yield [call]
    if scenario != "default":
        # Run more than 16 turns and use more than 128 distinct call IDs.
        for _ in range(16):
            yield [("read_file", dict(path=PATH))] * 8


def arguments(args):
    return json.dumps(args, separators=(",", ":")).encode()


def replies(edition, scenario):
    def frame(payload):
        return struct.pack("<BI", 0x11, len(payload)) + payload

    def item(i, name, args):
        call_id = f"call_{i}".encode()
        body = arguments(args)
        return (bytes([TAGS[name], len(call_id)]) + call_id +
                struct.pack("<I", len(body)) + body)

    count = 0
    for batch in batches(edition, scenario):
        yield frame(bytes([len(batch)]) + b"".join(
            item(i, *call) for i, call in enumerate(batch, count)))
        count += len(batch)
    if scenario == "duplicate":
        # Reject the whole batch, including its valid first command.
        yield frame(bytes([2]) + item(count, "read_file", dict(path=PATH)) +
                    item(0, *SIEVE_CALLS[0]))
    else:
        yield frame(struct.pack("<BBI", 1, 7, 4) + b"done")


def build(tmp, edition, scenario):
    """Build just the offline service. Retain symbols for reading its last request."""
    data = ",\n".join(", ".join(map(str, reply)) for reply in replies(edition, scenario))
    (tmp / "replies.h").write_text("static uint8_t replies[] = {\n" + data + "\n};\n")
    lib = ROOT / "agent/lib"
    service = tmp / "offline.elf"
    subprocess.run([
        "clang", "-target", "x86_64-unknown-none-elf", "-ffreestanding", "-O1", "-fpie",
        "-mgeneral-regs-only", "-mno-red-zone", "-fno-stack-protector", "-fno-builtin",
        "-fno-asynchronous-unwind-tables", "-std=c11", "-Wall", "-Wextra", "-Werror",
        "-I.", "-I", ROOT / "kernel/include", "-I", ROOT / "agent",
        "-c", lib / "crt0.S", HERE / "service.c",
    ], cwd=tmp, check=True)
    subprocess.run([
        "ld.lld", "-nostdlib", "-static", "-no-pie", "-z", "max-page-size=4096",
        "-z", "noexecstack", "-T", lib / "user.ld", "-o", service, "crt0.o", "service.o",
    ], cwd=tmp, check=True)
    return service


def verify(history, children, commands, edition, scenario):
    calls = [call for batch in batches(edition, scenario) for call in batch]
    records = history["input"][1:]
    check(len(records) == 2 * len(calls), "missing calls in controller history")
    expected = bytearray()
    runs = []
    for i, (name, args) in enumerate(calls):
        body = arguments(args)
        expected.extend(struct.pack("<BI", TAGS[name], len(body)) + body)
        call, result = records[2*i:2*i+2]
        check(call["type"] == "function_call" and call["name"] == name and
              json.loads(call["arguments"]) == args and result["type"] == "function_call_output"
              and result["call_id"] == call["call_id"] == f"call_{i}", f"bad tool call {i}")
        reply = result["output"]
        if name == "stat":
            check(reply == f'stat("{DENIAL_PATH}") failed: -2 ENOENT (no such file or directory)',
                  "expected a fresh denial source path")
        elif name == "write_file":
            size = len(args["content"].encode())
            check(reply == f"wrote {size} bytes to {args['path']}", f"write_file failed: {reply!r}")
        elif name == "read_file":
            check(reply == SIEVE, f"read_file mismatch: {reply!r}")
        else:
            match = re.fullmatch(r"\[pid \d+ exited with status (\d+)\]\n(.*)", reply, re.S)
            check(match, f"unexpected run response: {reply!r}")
            runs.append((int(match[1]), match[2].encode()))

    check(commands == expected, "unexpected writes to the tool command pipe")
    check(len(children) == len(runs), "missing compiler child")
    if edition == "extended":
        error = f"{TOKEN_PATH}: Permission denied\n".encode()
        check(children == [([COMPILER, PROGRAM], 1, b"", error)],
              "expected only a permission diagnostic on stderr and exit status 1")
        check(runs == [(1, error)], "controller missed the permission diagnostic or exit status")
        return

    for i, (images, status, stdout, stderr) in enumerate(children):
        # Only the second compilation fails. Require its diagnostic on stderr
        # and verify no stale executable was loaded after the syntax error.
        expected = [COMPILER] if i == 1 else [COMPILER, PROGRAM]
        check(images == expected, f"unexpected ELF loads: {images!r}")
        check(not (stdout if i == 1 else stderr), f"unexpected output stream in run {i}")
        check(runs[i] == (status, stdout + stderr), f"run {i} disagrees with guest child")
    check(runs[0] == runs[3] == (0, b"1229\n"), "wrong prime count or exit status")
    check(runs[1][0] == 1 and b"error" in runs[1][1].lower(), "missing compiler error")
    check(runs[2] == (7, b"exit test\n"), "program exit status did not propagate")
