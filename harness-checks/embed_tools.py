#!/usr/bin/env python3
"""Generate the Lean byte lookup tree for the complete tools ELF."""
import argparse
from hashlib import sha256
from pathlib import Path
import re

TARGET = Path(__file__).resolve().parents[1] / "proofs/Harness/Spec/Images/Tools.lean"
BLOCK = 1024


def tree(data, start, stop, indent="  "):
    if stop == start + 1:
        value = int.from_bytes(data[BLOCK * start:BLOCK * stop], "little")
        return f"{indent}{value:#x}"
    mid = (start + stop) // 2
    left = tree(data, start, mid, indent + "  ")
    right = tree(data, mid, stop, indent + "  ")
    return f"{indent}if i < {mid} then\n{left}\n{indent}else\n{right}"


def embed(data, source):
    if not data.startswith(b"\x7fELF"):
        raise ValueError("expected tools.elf")
    head = source.split("def count :", 1)[0]
    head = re.sub(r"SHA-256 `[a-f0-9]{64}`", f"SHA-256 `{sha256(data).hexdigest()}`", head)
    tail = source[source.index("def image :"):]
    return (head + f"def count : Nat := {len(data)}\n\n"
            "private def block (i : Nat) : Nat :=\n"
            + tree(data, 0, (len(data) + BLOCK - 1) // BLOCK)
            + "\n\ndef atOffset (n : Nat) : UInt8 :=\n"
            "  if n < count then (block (n / 1024) >>> (8 * (n % 1024))).toUInt8 else 0\n\n"
            + tail)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    args = parser.parse_args()
    TARGET.write_text(embed(args.image.read_bytes(), TARGET.read_text()))
