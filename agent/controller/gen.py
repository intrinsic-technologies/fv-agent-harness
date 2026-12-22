"""Pin the core's request bytes at build time. No task text in diagnostics."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
AGENT = HERE.parent
WIRE = AGENT / "common/core_wire.h"
INSTRUCTIONS = HERE / "instructions.txt"
TOOLS = HERE / "tools.json"
MODEL = "gpt-6.2-sol"
EFFORT = "low"
# Built.initialSize, the start of core_initial and the two core_suffix offsets.
INITIAL = 0x2000
TASK = 0x2255
LAYOUTS = {"compact": (186, 0x2320), "extended": (682, 0x2510)}


def contract():
    src = WIRE.read_text()
    constants = {k: int(v, 0) for k, v in re.findall(
        r"^#define CORE_(\w+) (0x[0-9a-fA-F]+|[0-9]+)$", src, re.M)}
    tools = [dict(tag=int(tag), name=name, keys=keys.split())
             for tag, name, keys in re.findall(r'X\((\d+), (\w+), "([^"]+)"\)', src)]
    if [t["tag"] for t in tools] != list(range(constants["MESSAGE"])):
        raise ValueError("invalid wire table")
    return constants, tools


def digest(data):
    return dict(bytes=len(data), sha256=hashlib.sha256(data).hexdigest())


def quote(s):
    if not s or '\x00' in s:
        raise ValueError("empty or NUL-containing configuration text")
    return '"' + "".join(f"\\u{ord(c):04x}" if ord(c) < 32 else
                         '\\' + c if c in '"\\' else c for c in s) + '"'


def request_policy(model, effort):
    """Build the request fragments shared by the controller and the service."""
    c, table = contract()
    instructions = INSTRUCTIONS.read_text(encoding="utf-8").strip()
    schemas = json.loads(TOOLS.read_text(encoding="utf-8"))
    tools = json.dumps(schemas, separators=(",", ":"), ensure_ascii=False)
    if [(t["name"], t["parameters"]["required"]) for t in schemas] != [
            (t["name"], t["keys"]) for t in table]:
        raise ValueError("Controller tool schema differs from core_wire.h")
    head = ('{"model":' + quote(model) + ',"instructions":' + quote(instructions)
            + ',"input":[{"type":"message","role":"user","content":[{"type":"input_text",'
            '"text":').encode()
    suffix = ('],"tools":' + tools + ',"tool_choice":"auto","parallel_tool_calls":false,'
              '"reasoning":{"effort":' + quote(effort) + '}}').encode()
    fields = dict(instructions=instructions, tools=tools, model=model, effort=effort)
    return head, suffix, fields, c["REQUEST_MAX"]


def provider_suffix(suffix):
    """The service adds these fields when forwarding a controller request."""
    if not suffix.endswith(b"}}"):
        raise ValueError("review controller framing")
    return suffix[:-1] + (b',"store":false,"stream":false,"include":'
                          b'["reasoning.encrypted_content"],"max_output_tokens":4096}')


def configuration(task, model, effort):
    head, suffix, policy, limit = request_policy(model, effort)
    task = task.read_text(encoding="utf-8").strip()
    initial = head + quote(task).encode() + b'}]}'
    if len(initial) + len(suffix) > limit:
        raise ValueError("initial request exceeds v1 limit")
    fields = dict(task=task, **policy)
    meta = {k: digest(v.encode()) for k, v in fields.items()}
    meta.update(request_budget=contract()[0]["REQUEST_BUDGET"], initial_request=digest(initial + suffix), suffix=digest(suffix))
    return initial, suffix, meta


def read_task(template, source):
    """Read at most one byte past the field. JSON escaping cannot shrink UTF-8."""
    width, _ = LAYOUTS[template]
    with source.open("rb") as stream:
        data = stream.read(width + 1)
    if len(data) > width:
        raise ValueError(f"task exceeds {width} escaped UTF-8 bytes")
    return template, data


def task_images(ref, template, raw):
    """Instantiate TaskText without recompiling or changing any other ELF bytes."""
    width, suffix_at = LAYOUTS[template]
    if len(raw) > width:
        raise ValueError(f"task exceeds {width} escaped UTF-8 bytes")
    try:
        escaped = quote(raw.decode("utf-8")).encode("utf-8")[1:-1]
    except UnicodeError as exc:
        raise ValueError("invalid UTF-8 task") from exc
    if len(escaped) > width:
        raise ValueError(f"task exceeds {width} escaped UTF-8 bytes")

    image = ref["controller_" + template]
    head, suffix, _, _ = request_policy(MODEL, EFFORT)
    end = TASK + width
    close = b'"}]}'
    provider = provider_suffix(suffix)
    if (image[INITIAL:TASK] != head + b'"'
            or image[end:end + len(close) + 1] != close + b"\0"
            or not image.startswith(suffix + b"\0", suffix_at)
            or provider + b"\0" not in ref["service"]):
        raise ValueError("request policy differs from the pinned images")
    controller = image[:TASK] + escaped.ljust(width, b" ") + image[end:]
    return controller, controller[INITIAL:end + len(close)] + provider


def write_task(out, template, source):
    sys.path.insert(0, str(AGENT.parent / "harness-checks"))
    from check_pair import reference

    controller, request = task_images(reference(), *read_task(template, source))
    out.mkdir(mode=0o700)
    (out / "core.elf").write_bytes(controller)
    (out / "initial-request.json").write_bytes(request)


def c_string(name, data):
    # Fixed-width octal for arbitrary UTF-8, including quotes and backslashes.
    literals = ['"' + ''.join(f'\\{b:03o}' for b in data[i:i+64]) + '"'
                for i in range(0, len(data), 64)]
    return f"static const uint8_t {name}[] =\n" + "\n".join(literals) + ";\n"


def generate():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("out", type=Path)
    parser.add_argument("inputs", type=Path, nargs="?", help="stock build inputs directory")
    parser.add_argument("--model", default=MODEL)
    parser.add_argument("--effort", default=EFFORT)
    parser.add_argument("--template", choices=LAYOUTS, help="instantiate a pinned controller ELF")
    parser.add_argument("--task", type=Path, help="UTF-8 file, including any trailing newline")
    a = parser.parse_args()
    if a.template or a.task:
        if not (a.template and a.task) or a.inputs or (a.model, a.effort) != (MODEL, EFFORT):
            parser.error("use OUT --template NAME --task FILE with the fixed model and effort")
        try:
            return write_task(a.out, a.template, a.task)
        except (OSError, ValueError) as exc:
            sys.exit(str(exc))
    if not a.inputs:
        parser.error("expected INPUTS or --template NAME --task FILE")
    try:
        first, suffix, meta = configuration(a.inputs / "task.txt", a.model, a.effort)
    except UnicodeError:
        sys.exit("invalid UTF-8 configuration")
    except ValueError as e:
        sys.exit(str(e))
    a.out.mkdir(parents=True, exist_ok=True)
    header = (c_string("core_initial", first)
              + c_string("core_suffix", suffix)).encode()
    (a.out / "core_config.h").write_bytes(header)
    # Byte-for-byte HTTP body for a relay to compare before parsing JSON.
    body = first + provider_suffix(suffix)
    (a.out / "initial-request.json").write_bytes(body)
    meta["provider_initial_request"] = digest(body)
    meta["header"] = digest(header)
    (a.out / "config.json").write_text(json.dumps(meta, indent=2) + "\n")


if __name__ == "__main__":
    generate()
