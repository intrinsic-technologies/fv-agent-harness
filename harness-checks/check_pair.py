#!/usr/bin/env python3
"""Check complete kernel and service images against the pinned Lean byte templates.

--pair checks membership in one permitted deployment. It does not authenticate
the selected TLS name or trust anchor. --service checks a direct or relay
service build against its requested route, HTTPS name and trust anchors.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import struct
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "harness-checks"))
from agent.service.profile import DIRECT_HOST, RELAY_HOST, network, relay_issuer

# File offsets in Kernel.Spec.Guarantees.Configured and Harness.Spec.Images.Service.
FILTER = 0xD3C0
SOCKET = slice(0x2E480, 0x2E498)
NAME = slice(0x28156, 0x28164)
AUTHORITY = slice(0x28800, 0x2880E)
ANCHOR = slice(0x28E60, 0x2906D)


def reference():
    from check_images import EXPECTED, reference_images

    files = reference_images(ROOT)
    files["kernel"] = (ROOT / "kernel/artifacts/kernel-aws-metal.elf").read_bytes()
    pins = tomllib.loads((ROOT / "PINS.toml").read_text())
    expected = dict(EXPECTED, kernel=pins["artifacts"]["kernel_elf_sha256"])
    for role, data in files.items():
        if sha256(data).hexdigest() != expected[role]:
            raise ValueError(f"{role} reference pin mismatch")
    return files


def filter_record(net):
    _, router, local, peer, port = net
    return struct.pack("<6s6xIIH2x", router, local, peer, port)


def socket_bytes(record):
    # In the service, the learned MAC placeholder precedes the router MAC.
    return bytes(6) + record[:6] + record[12:22] + bytes(2)


def reconstruct(ref, record, host, anchor):
    """Use one destination for both images. Leave every fixed byte intact."""
    kernel = bytearray(ref["kernel"])
    kernel[FILTER:FILTER+6] = record[:6]
    kernel[FILTER+12:FILTER+22] = record[12:22]
    service = bytearray(ref["service"])
    service[SOCKET] = socket_bytes(record)
    service[NAME] = service[AUTHORITY] = host
    service[ANCHOR] = anchor
    return bytes(kernel), bytes(service)


def matches(ref, kernel, service):
    if len(kernel) != len(ref["kernel"]) or len(service) != len(ref["service"]):
        return False
    record = kernel[FILTER:FILTER+24]
    host = service[NAME]
    if (not any(record[:6]) or record[0] & 1 or not any(record[20:22])
            or not re.fullmatch(rb"[a-z0-9.-]{14}", host)):
        return False
    return (kernel, service) == reconstruct(ref, record, host, service[ANCHOR])


def matches_files(ref, files, edition=None):
    kernel, service, tools, controller = files
    editions = ("compact", "extended") if edition is None else (edition,)
    return (tools == ref["tools"]
            and any(controller == ref["controller_" + ed] for ed in editions)
            and matches(ref, kernel, service))


def configured_pair(ref, profile, issuer=None):
    """Bind the builder's selected route, logical host and second trust anchor."""
    record = filter_record(network(profile, relay=issuer is not None))
    if issuer is not None:
        return reconstruct(ref, record, RELAY_HOST.encode("ascii"), relay_issuer(issuer))
    return reconstruct(ref, record, DIRECT_HOST.encode("ascii"), ref["service"][ANCHOR])


def controls(ref):
    # The sample uses a router MAC that starts with two zero bytes.
    record = bytes.fromhex("00005e000101 000000000000 0a0200c0 076433c6 5322 0000")
    sample = reconstruct(ref, record, b"sample.example", bytes(range(256))*2 + bytes(13))
    pinned = ref["kernel"], ref["service"]
    for pair in (pinned, sample):
        if not matches(ref, *pair):
            raise ValueError("rejected a valid kernel and service")
    if configured_pair(ref, ROOT / "agent/service/synthetic.json") != pinned:
        raise ValueError("synthetic profile does not reproduce the reference images")

    def reject(kernel, service):
        if matches(ref, kernel, service):
            raise ValueError("accepted a modified or inconsistent kernel and service")

    kernel, service = sample
    reject(pinned[0], service)
    reject(kernel, pinned[1])
    for index, offsets in enumerate((
        range(FILTER-1, FILTER+25),
        [*range(SOCKET.start-1, SOCKET.stop+1), *range(NAME.start-1, NAME.stop+1),
         *range(AUTHORITY.start-1, AUTHORITY.stop+1), 0x28900, ANCHOR.start-1, ANCHOR.stop],
    )):
        data = sample[index]
        for off in [0, *offsets, len(data)-1]:
            bad = data[:off] + bytes([data[off] ^ 1]) + data[off+1:]
            reject(*(sample[:index] + (bad,) + sample[index+1:]))
        for bad in (data[:-1], data + b"\0"):
            reject(*(sample[:index] + (bad,) + sample[index+1:]))
    for invalid in (bytes(6) + record[6:], b"\x03" + record[1:], record[:20] + bytes(4)):
        reject(*reconstruct(ref, invalid, service[NAME], service[ANCHOR]))
    for host in (b"\0ample.example", b"Sample.example", b"sample.exampl\n"):
        reject(*reconstruct(ref, record, host, service[ANCHOR]))
    return sample


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--pair", nargs=2, type=Path, metavar=("KERNEL", "SERVICE"))
    mode.add_argument("--service", type=Path)
    mode.add_argument("--self-test", action="store_true")
    parser.add_argument("--network", type=Path, metavar="PROFILE")
    parser.add_argument("--certs", type=Path, metavar="PEM_DIRECTORY",
                        help="accepted from service.sh, the reference image fixes the stock roots")
    parser.add_argument("--relay-issuer-der", type=Path, metavar="CA_DER",
                        help="select the private relay and check its exact second trust anchor")
    args = parser.parse_args()
    if bool(args.service) != bool(args.network):
        parser.error("use --service and --network together")
    if (args.certs or args.relay_issuer_der) and not args.service:
        parser.error("--certs and --relay-issuer-der are only valid with --service")
    ref = reference()
    if args.self_test:
        controls(ref)
        print("Kernel and service image controls passed.")
    elif args.pair:
        if not matches(ref, *(path.read_bytes() for path in args.pair)):
            raise ValueError("kernel and service do not match a single permitted deployment")
        print("Kernel and service match one permitted deployment (Python byte comparison).")
    else:
        _, expected = configured_pair(ref, args.network, args.relay_issuer_der)
        if args.service.read_bytes() != expected:
            raise ValueError("service differs from the requested network profile or trust policy")
        print("Service matches the requested profile byte for byte.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(str(exc))
