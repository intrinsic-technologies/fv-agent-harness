"""Check the four boot executables and optionally their GRUB serial measurements."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "harness-checks"))
import check_pair
from agent.controller.gen import LAYOUTS, read_task, task_images

IMAGES = ("kernel.elf", "service.elf", "tools.elf", "core.elf")


def manifest(directory, task=None):
    ref = check_pair.reference()
    files = [(directory / name).read_bytes() for name in IMAGES]
    kernel, service, tools, controller = files
    if not check_pair.matches(ref, kernel, service):
        raise ValueError("kernel.elf and service.elf are not a permitted deployment")
    if tools != ref["tools"]:
        raise ValueError("tools.elf does not match the proved tools image")
    if task is None:
        if controller not in (ref["controller_compact"], ref["controller_extended"]):
            raise ValueError("core.elf does not match either stock controller")
    else:
        expected, _ = task_images(ref, *task)
        if controller != expected:
            raise ValueError("core.elf does not match the requested task and template")
    return [(sha256(data).hexdigest(), name) for data, name in zip(files, IMAGES)]


def check_serial(data, expected):
    # GRUB wraps between digest and path on an 80-column serial terminal.
    records = re.findall(rb"(?m)^[ \t\r]*([a-fA-F0-9]{64})\s+/boot/(\S+)[ \t\r]*$", data)
    if len(records) != len(expected):
        raise ValueError("expected exactly four GRUB SHA-256 measurements in the serial log")
    for (digest, path), (want, name) in zip(records, expected):
        if path != name.encode() or digest.lower() != want.encode():
            raise ValueError(f"GRUB measurement does not match the checked {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--serial", type=Path)
    parser.add_argument("--template", choices=LAYOUTS)
    parser.add_argument("--task", type=Path, help="original UTF-8 task file, including any final newline")
    args = parser.parse_args()
    if bool(args.template) != bool(args.task):
        parser.error("use --template and --task together")
    task = read_task(args.template, args.task) if args.task else None
    expected = manifest(args.directory, task)
    if args.serial:
        check_serial(args.serial.read_bytes(), expected)
    for digest, name in expected:
        print(f"{digest}  {name}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(str(exc))
