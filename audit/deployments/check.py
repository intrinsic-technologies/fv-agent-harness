"""Compare a kernel and service, or a measured four-file deployment, with the Lean images.

Use --pair KERNEL SERVICE for a prospective build or --files KERNEL SERVICE
TOOLS CONTROLLER with --sha256 in the same order for a deployment record.
Use --controller CORE --template NAME --task FILE --request REQUEST to
check a task-specific controller and first HTTP body in Python. These three
extra options also work with --files for a full Python and Lean deployment check.
Prebuild the imported Lean modules in proofs/ before running the Lean check.
"""
import argparse
import json
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "harness-checks"))
import check_pair
from agent.controller.gen import LAYOUTS, TASK, read_task, task_images

ROLES = ("KERNEL", "SERVICE", "TOOLS", "CONTROLLER")


def check_hashes(files, hashes):
    for role, data, digest in zip(ROLES, files, hashes, strict=True):
        if sha256(data).hexdigest() != digest.lower():
            raise ValueError(f"{role} does not match recorded SHA-256")


def check_lean(files, test=False, task=None):
    cmd = ["lake", "env", "lean", "--run", "audit/deployments/Check.lean"]
    if len(files) == 2:
        cmd.append("--pair")
    if test:
        cmd.append("--self-test")
    if task is not None:
        template, raw = task
        cmd += ["--task", template]
        files = (*files, raw)
    # Send the identical in-memory bytes that passed the Python checks.
    if subprocess.run(cmd, cwd=ROOT / "proofs", input=b"".join(files)).returncode:
        raise ValueError("Lean check failed")


def check_task(ref, task, controller, request):
    expected, body = task_images(ref, *task)
    if controller != expected:
        raise ValueError("controller differs from the requested task and template")
    if request != body:
        raise ValueError("initial request differs from the expected provider body")


def task_controls(ref, python_only):
    raw = 'Read "α"\nthen C:\\work\r\n'.encode()
    escaped = r'Read \"α\"\u000athen C:\\work\u000d\u000a'.encode()
    for template, (width, _) in LAYOUTS.items():
        task = template, raw
        core, request = task_images(ref, *task)
        check_task(ref, task, core, request)
        base = ref["controller_" + template]
        end = TASK + width
        if core != base[:TASK] + escaped.ljust(width, b" ") + base[end:]:
            raise ValueError("task encoding, padding or image boundaries changed")
        text = json.loads(request)["input"][0]["content"][0]["text"]
        if text != raw.decode() + " " * (width - len(escaped)):
            raise ValueError("task in initial request differs from the padded input")
        if not python_only:
            check_lean((ref["kernel"], ref["service"], ref["tools"], core), task=task)
        exact = b"x" * (width - 6) + b"\n"
        task_images(ref, template, exact)
        for bad in (b"", b"\0", b"\xff", exact + b"!", b"x" * (width + 1)):
            try:
                task_images(ref, template, bad)
            except ValueError:
                continue
            raise ValueError("accepted invalid or oversized task text")

        def reject(image, body):
            try:
                check_task(ref, task, image, body)
            except ValueError:
                return
            raise ValueError("accepted a modified controller or provider request")

        for off in (0, TASK - 1, TASK, end - 1, end, len(core) - 1):
            reject(core[:off] + bytes([core[off] ^ 1]) + core[off+1:], request)
        reject(core[:-1], request)
        reject(core + b"\0", request)
        reject(core, request + b" ")


def controls(ref, python_only):
    task_controls(ref, python_only)
    sample = check_pair.controls(ref)
    pinned = ref["kernel"], ref["service"], ref["tools"], ref["controller_compact"]
    varied = *sample, ref["tools"], ref["controller_extended"]
    for files in (pinned, varied):
        if not check_pair.matches_files(ref, files):
            raise ValueError("rejected a valid control")
        if not python_only:
            check_lean(files, test=True)
    if not python_only:
        check_lean(sample)

    # Both ends of the embedded TinyCC segment must stay fixed.
    for index, offsets in ((2, (0xE000, 0xE000 + 0x68320 - 1)), (3, ())):
        data = varied[index]
        mutations = [data[:-1], data + b"\0"]
        for off in (0, *offsets, len(data) - 1):
            mutations.append(data[:off] + bytes([data[off] ^ 1]) + data[off+1:])
        for bad in mutations:
            if check_pair.matches_files(ref, varied[:index] + (bad,) + varied[index+1:]):
                raise ValueError(f"accepted a modified {ROLES[index]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--files", nargs=4, type=Path, metavar=ROLES)
    mode.add_argument("--controller", type=Path, metavar="CORE",
                      help="compare only the controller and initial request in Python")
    mode.add_argument("--pair", nargs=2, type=Path, metavar=ROLES[:2])
    mode.add_argument("--self-test", action="store_true")
    parser.add_argument("--template", choices=LAYOUTS)
    parser.add_argument("--task", type=Path, help="original unpadded UTF-8 task file")
    parser.add_argument("--request", type=Path, help="initial-request.json from the generator")
    parser.add_argument("--sha256", nargs=4, metavar=ROLES)
    parser.add_argument("--python-only", action="store_true",
                        help="skip Lean for --self-test or --pair")
    args = parser.parse_args()
    if bool(args.files) != bool(args.sha256) or (args.files and args.python_only):
        parser.error("--files requires --sha256 and Lean, --sha256 is only valid with --files")
    task = None
    if args.controller or args.template or args.task or args.request:
        if not ((args.controller or args.files) and args.template and args.task and args.request):
            parser.error("use --template, --task and --request together with --controller or --files")
        task = read_task(args.template, args.task)
    checks = "Python only" if args.python_only else "Python and Lean"
    if args.self_test:
        controls(check_pair.reference(), args.python_only)
        print(f"Deployment controls passed ({checks}).")
    elif args.controller:
        check_task(check_pair.reference(), task, args.controller.read_bytes(), args.request.read_bytes())
        print("Controller and initial request match the task and pinned template (Python only).")
    elif args.pair:
        files = tuple(path.read_bytes() for path in args.pair)
        if not check_pair.matches(check_pair.reference(), *files):
            raise ValueError("kernel and service do not match a single permitted deployment")
        if not args.python_only:
            check_lean(files)
        print(f"Kernel and service match one permitted deployment ({checks}).")
    else:
        files = tuple(path.read_bytes() for path in args.files)
        check_hashes(files, args.sha256)
        ref = check_pair.reference()
        if task is not None:
            check_task(ref, task, files[3], args.request.read_bytes())
            if files[2] != ref["tools"] or not check_pair.matches(ref, *files[:2]):
                raise ValueError("kernel, service or tools differ from the permitted images")
        elif not check_pair.matches_files(ref, files):
            raise ValueError("files do not match a single permitted deployment")
        check_lean(files, task=task)
        print("All four SHA-256s and Lean images match one permitted deployment.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(str(exc))
