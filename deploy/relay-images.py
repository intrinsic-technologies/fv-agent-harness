#!/usr/bin/env python3
"""Prepare both stock controllers or one custom task for a private relay, offline."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "harness-checks"))
from agent.controller.gen import EFFORT, LAYOUTS, MODEL, configuration, provider_suffix, read_task, task_images
from check_pair import configured_pair, matches_files, reference


def prepare(programs, service, route, issuer, task=None):
    ref = reference()
    kernel, expected = configured_pair(ref, route, issuer)
    client = service.read_bytes()
    if client != expected:
        raise ValueError("the compiled service differs from the requested relay deployment")

    files = {"kernel.elf": kernel}
    layouts = LAYOUTS if task is None else (task[0],)
    for layout in layouts:
        tools = (programs / layout / "tools.elf").read_bytes()
        controller = (programs / layout / "core.elf").read_bytes()
        if not matches_files(ref, (kernel, client, tools, controller), layout):
            raise ValueError(f"unexpected program image for {layout}")
        if task is None:
            first, suffix, _ = configuration(ROOT / "agent/controller" / layout / "task.txt",
                                             MODEL, EFFORT)
            request = first + provider_suffix(suffix)
            if (first + b"\0" not in controller or suffix + b"\0" not in controller
                    or provider_suffix(suffix) + b"\0" not in client):
                raise ValueError(f"request policy differs from the images for {layout}")
        else:
            # Apply the task only after checking the complete stock build.
            controller, request = task_images(ref, *task)
        files.update({f"{layout}/core.elf": controller, f"{layout}/tools.elf": tools,
                      f"{layout}/service.elf": client, f"{layout}/initial-request.json": request})
    return files


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("out", type=Path, help="fresh directory outside the repository")
    parser.add_argument("--programs", type=Path, required=True, help="agent/build.sh output")
    parser.add_argument("--service", type=Path, required=True, help="rebuilt relay service.elf")
    parser.add_argument("--network", type=Path, required=True)
    parser.add_argument("--relay-issuer-der", type=Path, required=True)
    parser.add_argument("--template", choices=LAYOUTS, help="package only this layout for --task")
    parser.add_argument("--task", type=Path, help="original UTF-8 task file, including any final newline")
    args = parser.parse_args()
    if bool(args.template) != bool(args.task):
        parser.error("use --template and --task together")
    task = read_task(args.template, args.task) if args.task else None
    files = prepare(args.programs, args.service, args.network, args.relay_issuer_der, task)
    args.out.mkdir(mode=0o700)
    manifest = []
    for name, data in files.items():
        target = args.out / name
        target.parent.mkdir(exist_ok=True)
        target.write_bytes(data)
        manifest.append(f"{sha256(data).hexdigest()}  {name}\n")
    (args.out / "SHA256SUMS").write_text("".join(manifest))
    print("Images match the requested relay profile. Compare the recorded boot hashes separately.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(str(exc))
