#!/usr/bin/env python3
"""Exercise the service histories with scripted calls and captured QEMU exchanges."""
import ctypes
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from fixture import ROOT, arguments, batches, check, replies

sys.path.insert(0, str(ROOT))
from agent.controller.gen import (EFFORT, LAYOUTS, MODEL, TASK, configuration, provider_suffix,
                                  quote, request_policy)
from agent.service.profile import public_policy

CUSTOM_TASKS = {
    "compact": ('Compile and run "primes.c" with TinyCC.\n'
                'Check the count below 10,000, then test errors and recovery. '
                'Vérifier la sortie «1229\\n».\n'),
    "extended": ('Compile "denial.c" and check file permissions.\n'
                 'Report the diagnostic and exit code. Vérifier le refus EACCES.\n'),
}


def custom_controller(tmp, edition, stock):
    """Run the CLI and check the entire ELF and first provider request."""
    task = tmp / "task.txt"
    raw = CUSTOM_TASKS[edition]
    task.write_bytes(raw.encode())
    out = tmp / "custom"
    subprocess.run([sys.executable, "-B", ROOT / "agent/controller/gen.py", out,
                    "--template", edition, "--task", task], check=True)
    # The controller writes control characters as six-byte Unicode escapes.
    escaped = rb"\u000a".join(json.dumps(line, ensure_ascii=False)[1:-1].encode()
                              for line in raw.split("\n"))
    width, _ = LAYOUTS[edition]
    field = escaped.ljust(width)
    core = out / "core.elf"
    check(core.read_bytes() == stock[:TASK] + field + stock[TASK + width:],
          "custom controller changed bytes outside its task or used the wrong encoding")
    head, suffix, _, _ = request_policy(MODEL, EFFORT)
    initial = head + b'"' + field + b'"}]}' + provider_suffix(suffix)
    check((out / "initial-request.json").read_bytes() == initial, "wrong custom initial request")
    return core, initial


class Body(ctypes.Structure):
    _fields_ = [("data", ctypes.c_void_p), ("length", ctypes.c_uint)]


def build(tmp):
    service = ROOT / "agent/service"
    (tmp / "policy.h").write_text(public_policy(MODEL, EFFORT))
    subprocess.run([
        "clang", "-ffreestanding", "-O2", "-fPIC", "-std=c11", "-Wall", "-Wextra", "-Werror",
        "-I.", "-c", service / "history.c", service / "decoder/response.c",
    ], cwd=tmp, check=True)
    subprocess.run(["ld.lld", "-shared", "-o", "history.so", "history.o", "response.o"],
                   cwd=tmp, check=True)


def invoke(fn, body):
    result = fn(body, len(body))
    return ctypes.string_at(result.data, result.length) if result.length else b""


def encode(value):
    return json.dumps(value, separators=(",", ":"), ensure_ascii=False).encode()


def library(tmp, scenario):
    # Each job gets fresh process-local service state.
    lib = ctypes.CDLL(shutil.copyfile(tmp / "history.so", tmp / f"{scenario}.so"))
    for fn in (lib.admit, lib.deliver):
        fn.argtypes = [ctypes.c_char_p, ctypes.c_uint]
        fn.restype = Body
    return lib


def response(output):
    return encode(dict(status="completed", model=MODEL, output=output))


def final_message():
    return dict(type="message", role="assistant",
                content=[dict(type="output_text", text="done")])


def result_bytes(item):
    # The guest uses Unicode escapes even for line feeds in compiler output.
    fields = encode(dict(type="function_call_output", call_id=item["call_id"]))
    return fields[:-1] + b',"output":' + quote(item["output"]).encode() + b'}'


def replay(tmp, initial, transcript, history, edition, scenario):
    """Replay the exact controller requests with the production service history code."""
    build(tmp)
    lib = library(tmp, "replay")
    _, suffix, _, _ = request_policy(MODEL, EFFORT)
    tail = provider_suffix(suffix)
    provider = initial.removesuffix(tail)
    expected = list(replies(edition, scenario))
    check(len(transcript) == len(expected), "unexpected number of guest exchanges")
    records = history["input"][1:]
    pos = 0
    for i, ((request, reply), frame) in enumerate(zip(transcript, expected, strict=True)):
        check(reply == frame, f"wrong guest response at turn {i + 1}")
        check(invoke(lib.admit, request) == provider + tail,
              f"wrong provider request at turn {i + 1}")
        if i + 1 < len(transcript):
            # The controller interleaves each call with its result. The provider
            # receives the entire batch of calls followed by the results in order.
            end = pos + 2 * frame[5]
            output = records[pos:end:2]
            results = records[pos + 1:end:2]
            provider += b"," + b",".join(map(encode, output))
            provider += b"," + b",".join(map(result_bytes, results))
            pos = end
        else:
            check(pos == len(records), "missing tool results in guest transcript")
            if scenario == "duplicate":
                fresh = dict(records[-2], call_id=f"call_{pos // 2}")
                check(not invoke(lib.deliver, response([fresh, records[0]])),
                      "service accepted a duplicate ID from the first turn")
                check(not invoke(lib.admit, request), "service reopened after rejecting a duplicate")
                continue
            output = [final_message()]
        check(invoke(lib.deliver, response(output)) == reply[5:],
              f"service projected a different reply at turn {i + 1}")
    check(bool(lib.finished()) == (scenario != "duplicate"), "wrong terminal state in replay")
    print(f"PASS {edition} custom task, {len(transcript)} guest exchanges replayed through history.c")


def run(tmp, scenario):
    lib = library(tmp, scenario)
    task = ROOT / "agent/controller/compact/task.txt"
    controller, suffix, _ = configuration(task, MODEL, EFFORT)
    if scenario in ("custom", "retask"):
        sys.path.insert(0, str(ROOT / "harness-checks"))
        from check_pair import reference

        work = tmp / scenario
        work.mkdir()
        _, initial = custom_controller(work, "compact", reference()["controller_compact"])
        controller = initial.removesuffix(provider_suffix(suffix))
    start = controller
    provider = controller
    expected = replies("compact", "long")
    count = 0

    def check_request():
        body = invoke(lib.admit, controller + suffix)
        check(body == provider + provider_suffix(suffix), f"wrong provider request after {count} calls")

    def respond(output):
        return invoke(lib.deliver, response(output))

    for batch in batches("compact", "long"):
        check_request()
        # Reasoning belongs only in the provider's copy of history.
        output = [dict(type="reasoning", encrypted_content="private")]
        results = []
        for name, args in batch:
            call_id = f"call_{count}"
            call = dict(type="function_call", call_id=call_id, name=name,
                        arguments=arguments(args).decode())
            result = dict(type="function_call_output", call_id=call_id, output="ok")
            controller += b"," + encode(call) + b"," + encode(result)
            output.append(call)
            results.append(result)
            count += 1
        check(respond(output) == next(expected)[5:], f"wrong controller batch at call {count}")
        check(not lib.finished(), "premature final message")
        provider += b"," + b",".join(map(encode, output + results))

    check(count == 137, "expected 137 distinct call IDs")
    if scenario in ("rewrite", "retask"):
        if scenario == "retask":
            other = start.replace(b"primes.c", b"sample.c", 1)
            check(other != start, "expected a task-only change")
            changed = other + controller[len(start):]
        else:
            changed = controller.replace(b"call_0", b"fake_0", 1)
        check(not invoke(lib.admit, changed + suffix), "accepted a change to prior history")
        check(not invoke(lib.admit, controller + suffix), "accepted a retry after rejecting history")
    else:
        check_request()
        message = final_message()
        if scenario == "duplicate":
            repeated = dict(call, call_id="call_0")
            check(not respond([repeated]), "accepted a repeated ID from the first turn")
            check(not respond([message]), "accepted a retry after rejecting a repeated ID")
        else:
            check(respond([message]) == next(expected)[5:] and lib.finished(), "missing final message")
    check(not invoke(lib.admit, controller + suffix), "reopened a closed conversation")
    print(f"PASS service history {scenario} after {count} calls")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="fv-history-") as directory:
        folder = Path(directory)
        build(folder)
        for case in ("long", "duplicate", "rewrite", "custom", "retask"):
            run(folder, case)
