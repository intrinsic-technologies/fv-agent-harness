#!/usr/bin/env python3
"""Verify embedded user-space binary digests in Harness image modules and kernel support fixtures."""
from __future__ import annotations

import argparse
import hashlib
import pathlib
import re
import runpy
import struct
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]

EXPECTED = {
    "service": "d6cbbf2798ed8040c7b15e6f27fd8679f0a090beb6319e2b859383fa1322aa3b",
    "controller_compact": "3da6bed27dca16ee49f94b22b86efe31c577f38395b453db66471b1d29c0fde5",
    "controller_extended": "0b016fc0c1d0969b9e78f8f5e467baa9ec3c1229023c80e0b2590938337d22ac",
    "tools": "2f2765b6197bf8146e5e7868341237a3b770b2f7830e3853b8e0326c862c82db",
    "load0.bin": "21656b8bc4804b3ca8db18859c70c64b7a9fc472f74423deb39cb2540d49dae6",
    "shift64.bin": "da8874b0dfed1936c7f86a2998b92080c8e24de46b54d877be2fd2b660df906f",
}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def decode_words_list(text: str, count: int, width: int) -> bytes:
    m = re.search(r"\[([^\]]+)\]", text, re.S)
    if not m:
        raise ValueError("missing word list")
    words = [int(tok, 16) for tok in re.findall(r"0x[0-9a-fA-F]+", m.group(1))]
    buf = bytearray()
    for w in words:
        buf.extend(w.to_bytes(width, "little"))
    return bytes(buf[:count])


def decode_block_tree(text: str, count: int, width: int) -> bytes:
    # `block` is a binary search tree whose leaves are `0x...` in exact index order 0, 1, 2, ...
    body = text.split("private def block", 1)[1].split("def referenceByte", 1)[0].split("def atOffset", 1)[0]
    leaves = [int(tok, 16) for tok in re.findall(r"0x[0-9a-fA-F]+", body)]
    buf = bytearray()
    for w in leaves:
        buf.extend(w.to_bytes(width, "little"))
    return bytes(buf[:count])


def reference_images(repo_root: pathlib.Path) -> dict[str, bytes]:
    """Decode the public reference bytes before applying any deployment fields."""
    images = repo_root / "proofs/Harness/Spec/Images"
    service = (images / "Service.lean").read_text()
    ctrl = (images / "Controller.lean").read_text().split("private def words", 1)[1]
    compact, extended = ctrl.split("| .compact =>", 1)[1].split("| .extended =>", 1)
    tools = (images / "Tools.lean").read_text()
    return {
        "service": decode_block_tree(service, 242968, 1024),
        "controller_compact": decode_words_list(compact, 13464, 64),
        "controller_extended": decode_words_list(extended, 13464, 64),
        "tools": decode_block_tree(tools, 486248, 1024),
    }


def program_pins(root: pathlib.Path, edition: str) -> dict[str, str]:
    """Both editions install compact/tools.elf. Only the controller varies."""
    lines = (root / "harness-checks/roles.sha256").read_text().splitlines()
    roles = [line.split() for line in lines if line.strip() and not line.startswith("#")]
    pins = {}
    for name, path in (("tools.elf", "compact/tools.elf"), ("core.elf", f"{edition}/core.elf")):
        matches = [digest for digest, image in roles if image == path]
        if len(matches) != 1:
            raise ValueError(f"expected one pin for {path} in roles.sha256, found {len(matches)}")
        pins[name] = matches[0]
    return pins


def verify_compiler(root: pathlib.Path, tools: bytes) -> None:
    """Check the compiler segment, its standalone pin and the byte lookup tree."""
    # Entry 3 is the read-only segment that the installer copies into /work.
    phoff = struct.unpack_from("<Q", tools, 32)[0]
    phsize, phnum = struct.unpack_from("<HH", tools, 54)
    if (phsize, phnum) != (56, 5):
        raise ValueError("unexpected tools program header table")
    header = struct.unpack_from("<II6Q", tools, phoff + 3 * phsize)
    if header != (1, 4, 0xe000, 0x100047000, 0x100047000, 0x68320, 0x68320, 4096):
        raise ValueError("incorrect TinyCC load segment")
    start, size = header[2], header[5]
    digest = sha256_bytes(tools[start:start + size])
    roles = (root / "harness-checks/roles.sha256").read_text()
    if re.findall(r"^([0-9a-f]{64})  compiler/tinycc[.]elf$", roles, re.M) != [digest]:
        raise ValueError("embedded TinyCC differs from its standalone pin")
    module = (root / "proofs/Harness/Spec/Images/Tools.lean").read_text()
    generator = runpy.run_path(str(ROOT / "harness-checks/embed_tools.py"))
    if module != generator["embed"](tools, module):
        raise ValueError("the tools byte lookup tree differs from the generated module")


def main(repo_root: pathlib.Path, programs: pathlib.Path | None = None) -> int:
    errors: list[str] = []
    harness = repo_root / "proofs/Harness"
    images = reference_images(repo_root)
    for name, data in images.items():
        got = sha256_bytes(data)
        if got != EXPECTED[name]:
            errors.append(f"{name} reference ELF sha256 mismatch: {got} != {EXPECTED[name]}")

    if not errors:
        try:
            for edition in ("compact", "extended"):
                pins = program_pins(repo_root, edition)
                for file, image in (("tools.elf", "tools"), ("core.elf", f"controller_{edition}")):
                    if pins[file] != EXPECTED[image]:
                        raise ValueError(f"{edition}/{file} pin differs from the embedded image")
            verify_compiler(repo_root, images["tools"])
        except (OSError, ValueError, struct.error) as exc:
            errors.append(str(exc))

    # KernelSupport ring-0 binary fixtures
    ring0 = harness / "Proofs/KernelSupport/LiftedRing0"
    for fn in ("load0.bin", "shift64.bin"):
        p = ring0 / fn
        if not p.is_file():
            errors.append(f"missing {p}")
        else:
            got = sha256_bytes(p.read_bytes())
            if got != EXPECTED[fn]:
                errors.append(f"{fn} sha256 mismatch: {got} != {EXPECTED[fn]}")

    if programs is not None:
        # Compare every byte with the three reference program images.
        for edition in ("compact", "extended"):
            for name in ("service", "tools", "core"):
                data = images[f"controller_{edition}" if name == "core" else name]
                path = programs / edition / f"{name}.elf"
                if not path.is_file() or path.read_bytes() != data:
                    errors.append(f"{path} differs from the embedded {edition} image")

    if errors:
        for e in errors:
            print(f"IMAGE ERROR: {e}", file=sys.stderr)
        return 1
    print("check_images.py: OK (service.elf, core.elf compact/extended, tools.elf, and ring-0 fixtures match pinned SHA-256 digests)")
    if programs is not None:
        print("check_images.py: OK (all six program files match the Lean images byte for byte)")
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", default=ROOT, type=pathlib.Path)
    parser.add_argument("--programs", type=pathlib.Path,
                        help="compare rebuilt compact/ and extended/ ELFs with the Lean embeddings")
    args = parser.parse_args()
    sys.exit(main(args.root.resolve(), args.programs))
