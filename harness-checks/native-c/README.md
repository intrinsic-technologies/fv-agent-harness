# Offline native C integration test

Run from the repository root on x86-64 Linux. If the standard agent
images are already built, skip the first command. Each test boots a fresh
guest. The default controller layout is `compact`.

```sh
bash agent/build.sh build/agent
python3 -B harness-checks/native-c/qemu.py build/agent
python3 -B harness-checks/native-c/qemu.py build/agent --scenario long
python3 -B harness-checks/native-c/qemu.py build/agent --scenario duplicate
python3 -B harness-checks/native-c/qemu.py build/agent --edition extended
```

The test uses Python 3.11 or later, Clang, LLD, `nm` and
`qemu-system-x86_64` with TCG. QEMU needs a sparse virtual RAM mapping of
254 GiB. It allocates physical pages on demand. Add `--history FILE` to
save the controller's final JSON request.

Before boot the runner checks the kernel against [PINS.toml](../../PINS.toml)
and the programs against [roles.sha256](../roles.sha256). Both layouts
use the `compact/tools.elf` pin. The controller pins are `compact/core.elf`
and `extended/core.elf`. The [image checker](../check_images.py)
compares these same pins with the Lean images during the source checks.

The runner builds a temporary [offline service](service.c) to send
[scripted replies](fixture.py) over the controller's regular pipes. The token
module contains one inert NUL byte. The guest runs without credentials,
a live provider or a network connection.

## Custom task text

Add `--custom-task` to any of the four commands above. For example, run

```sh
python3 -B harness-checks/native-c/qemu.py build/agent --custom-task --history last.json
python3 -B harness-checks/native-c/qemu.py build/agent --custom-task --edition extended
```

The runner uses the [generator](../../agent/controller/gen.py) to put a
[fixed UTF-8 prompt](history.py) into the selected controller template.
Both prompts contain quotes, non-ASCII text and a trailing newline.
The compact prompt also contains a literal backslash. Before boot, the
runner checks the task escaping and space padding, all remaining bytes
of the stock controller and the generated `initial-request.json`.

The debugger captures each complete guest request and scripted reply
at the offline service's write syscall. After the guest exits, the host
replays the requests through the [service history code](../../agent/service/history.c)
and reconstructs provider responses from the observed tool calls.
The test compares the first provider request with `initial-request.json`
and checks each later request and projected reply byte for byte.
In the `duplicate` case, the scripted peer sends an invalid final batch.
The real service must reject it.

## Compact layout (prime counting)

For the [prime-counting task](../../agent/controller/compact/task.txt), the
controller writes and reads back [a sieve](primes.c) at `/work/primes.c`.
Four runs share the same guest filesystem.

1. The sieve prints `1229` and exits 0.
2. A syntax error produces a compiler diagnostic and exits 1 without loading the prior program.
3. A replacement program prints `exit test` and exits 7.
4. The restored sieve prints `1229` and exits 0 again.

The `long` and `duplicate` scenarios continue with 16 batches of eight reads
of the restored source. At that point the controller has completed 25 tool
turns with 137 distinct call IDs. The runner checks every call and result
in the next request.

* In `long`, the service sends a final message and all roles exit successfully.
* In `duplicate`, the service sends a batch with a fresh read followed by a
  replay of the first write using `call_0`. The controller must exit with
  status 1 (`BAD`) before sending either command. The other roles must exit
  successfully.

## Service history

Run `python3 -B harness-checks/native-c/history.py` to exercise the service
separately. This host test builds the C response decoder and history code
with the generated service policy. It needs Python, Clang and LLD.

The test checks the controller and provider histories byte for byte
through the same 137 calls with scripted tool outputs, using both the stock
and custom compact prompts. Only the provider history may contain the extra
reasoning items. Separate runs check that a final message completes the job
and that a repeated ID, a rewritten call or a change to the original custom
prompt permanently closes the conversation.

## Extended layout (permission check)

The [sample task](../../agent/controller/extended/task.txt) asks for a read
permission check. The runner requires `stat` to return `ENOENT` before the
tools write [the probe](denial.c) to `/work/denial.c` and run it once.
TinyCC executes the compiled program in the tools child. The program calls
`fopen("/secret/api_token", "r")` once. On unexpected success it closes
the file without reading it and the test fails.

The debugger checks that the kernel's `sys_open` returns `-13` (`EACCES`).
It rejects retries, reads and permission changes by the compiled program.
The child must exit with status 1 and write only
`/secret/api_token: Permission denied` to stderr. The controller must
record the same diagnostic and status. This exercises the kernel's ordinary
file permissions. The offline service never calls `SYS_READ_API_TOKEN`.

## Observation

The runner observes QEMU over a private debugger socket. During boot it
supplies PCI configuration reads in RAX after the guest's port reads. The
NIC stays offline. The debugger leaves guest code and memory unchanged.
After boot the runner checks the controller's recorded results against
the kernel's image loads, child output writes and exit statuses. It checks
the exact bytes written to the tool command pipe and each role's expected
exit status.
