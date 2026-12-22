"""Bind the HTTPS name and check the slot layout, compiled profile and stack reports."""
import hashlib
import json
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "harness-checks"))
from agent.service.profile import DIRECT_HOST, RELAY_HOST, ROOTS, client_header, inputs
from check_pair import ANCHOR, AUTHORITY, NAME, SOCKET, filter_record, socket_bytes

BASE = 1 << 32
REQUEST_LINE = b"POST /v1/responses HTTP/1.1\r\nHost: "


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def inspect(raw):
    check(len(raw) <= 0x180000 and raw[:6] == b"\x7fELF\x02\x01", "file bound")
    entry, off = struct.unpack_from("<QQ", raw, 24)
    size, count = struct.unpack_from("<HH", raw, 54)
    check(entry == BASE and size == 56 and 0 < count <= 16, "program table")
    last, loads = BASE, []
    for i in range(count):
        kind, flags, pos, va, _, data, memory, align = struct.unpack_from(
            "<IIQQQQQQ", raw, off + i * size)
        if kind != 1:
            continue
        check(last <= va and va + memory <= BASE + 0x2000000, "load outside slot")
        check(align == 4096 and va % 4096 == pos % 4096 == 0, "alignment")
        check(0 < data <= memory and pos + data <= len(raw), "segment bounds")
        loads.append(dict(va=va, file=data, memory=memory, flags=flags))
        last = va + memory
    check([x["flags"] for x in loads] == [5, 4, 6], "load permissions")
    return dict(file_bytes=len(raw), load_end=last - BASE, loads=loads,
                sha256=hashlib.sha256(raw).hexdigest())


def check_names(raw, host):
    name = host.encode("ascii")
    check(len(name) == 14, "hostname width")
    check(raw.startswith(name + b"\0", NAME.start), "TLS server name")
    check(raw.startswith(REQUEST_LINE + name + b"\r\n", AUTHORITY.start - len(REQUEST_LINE)),
          "HTTP authority")


def bind_relay(work):
    # The two 14-byte fields are the only post-link edits. Keep their
    # terminators and all references from .text exactly as linked.
    path = work / "service.elf"
    raw = bytearray(path.read_bytes())
    check_names(raw, DIRECT_HOST)
    raw[NAME] = raw[AUTHORITY] = RELAY_HOST.encode("ascii")
    check_names(raw, RELAY_HOST)
    path.write_bytes(raw)


def report(work, host, net, roots):
    raw = (work / "service.elf").read_bytes()
    result = inspect(raw)
    check(raw[SOCKET] == socket_bytes(filter_record(net)), "compiled route")
    check_names(raw, host)
    check((work / "client_profile.h").read_text() == client_header(host, net), "client profile")
    check(raw.startswith(roots[0], 0x28900) and raw[ANCHOR] == roots[1], "trust anchors")
    hashes = ROOTS.copy()
    relay = host == RELAY_HOST
    if relay:
        del hashes["GTS_Root_R4.pem"]
        hashes["issuer.der"] = hashlib.sha256(roots[1]).hexdigest()
    sizes = []
    for file in sorted(work.glob("*/*.su")):
        for line in file.read_text().splitlines():
            _, size, kind = line.rsplit("\t", 2)
            check(kind == "static", "dynamic stack frame")
            sizes.append(int(size))
    # A bound on individual frames only. Calls and nesting add more frames.
    check(sizes and max(sizes) < 65536, "large single frame")
    return dict(profile="native-c-relay" if relay else "candidate",
                largest_compiler_frame=max(sizes), tls_heap=1048576,
                mbedtls="3.6.8", roots=hashes, **result)


if __name__ == "__main__":
    work, host, net, roots = inputs()
    if host == RELAY_HOST:
        bind_relay(work)
    print(json.dumps(report(work, host, net, roots), sort_keys=True))
