# Checking a deployment

Start with a trusted checkout, a successful source pin check and a build of
the proofs. The checker needs [image recognizer](../../proofs/Harness/Proofs/DeploymentCheck.lean)
built for the same checkout. Run the following from the repository root on the
machine that holds the files. Keep private candidate files outside the checkout.

```sh
python3 audit/deployments/check.py --self-test
python3 audit/deployments/check.py \
  --files "$kernel" "$service" "$tools" "$controller" \
  --sha256 "$kernel_sha256" "$service_sha256" "$tools_sha256" "$controller_sha256"
```

Supply the four SHA-256 values from an independent, trusted deployment record.
The Python wrapper checks those digests, the reference pins and the complete
file contents. It passes the same bytes through stdin to
[the Lean checker](../../proofs/audit/deployments/Check.lean). The source-only
control suite can also run with `--self-test --python-only`.

To check just the network pair, run
`python3 audit/deployments/check.py --pair "$kernel" "$service"`. This supplies
the reference tools and the stock `compact` controller to the Lean image recognizer.
The standalone `python3 harness-checks/check_pair.py --pair "$kernel" "$service"`
performs the byte comparison without a Lean build. Use the four-file check
with independent measurements to identify a complete deployment.

The theorem [`Harness.Proofs.acceptedImages`](../../proofs/Harness/Proofs/Guarantees/SegmentClose.lean)
gives a permitted deployment and controller edition whose four images equal
the supplied files, together with the kernel and application guarantees for
that same deployment. The comparison includes
the kernel filter at file offset `0xd3c0`, the 24-byte read-only service
network block at `0x2e480`, both copies of the hostname, the second trust
anchor and every fixed byte. The first trust anchor, tools (including the
embedded TinyCC compiler) and every controller byte outside the task field
stay fixed for the selected template.

File membership alone cannot establish which files booted, whether the operator
approved a particular host or CA, or whether a certificate is valid. The
deployment fixes the second anchor's size. The operator must authenticate the
chosen bytes and check the intended host, endpoint and trust roots. The TLS
library contract and the other run assumptions still apply. A remote peer,
relay and any transformations it performs are outside the image check.

## Choosing a task

Use `--template` to select a controller layout by the size of the task
after JSON escaping. The `compact` layout holds up to 186 bytes and
`extended` holds up to 682 bytes. Use `--task` to replace the stock example
with your own text. The file must contain nonempty UTF-8 text without NUL.
The controller sends it to the provider, so keep credentials out of the file.

Run these commands from the repository root. They use the pinned images and
need no compiler. Use a new output directory inside a private parent directory.

```sh
private=$(mktemp -d)
task="$private/task.txt"
out="$private/programs"
printf '%s' 'Write and run a C program that prints "Hello".' > "$task"
python3 -IB agent/controller/gen.py "$out" --template compact --task "$task"
python3 -IB audit/deployments/check.py --controller "$out/core.elf" \
  --template compact --task "$task" --request "$out/initial-request.json"
```

The generator preserves leading and trailing whitespace, including any final
newline. A double quote or backslash takes two bytes after escaping. Each
control character below U+0020 takes six, including the newline escape
`\u000a`. Other characters retain their UTF-8 encoding. The limits exclude
the enclosing quotes. The generator fills the rest of the field with ASCII
spaces **inside the user message**. These spaces are visible to the provider.
A task file that already ends in spaces can therefore produce the same image
as a shorter file.

The stock build strips the final newline from each example, and the text
then fills its field exactly. When adapting a checked-in example with
`--task`, omit that newline. To reproduce the task of our hardware run (primes
below 20,000) in place of the `printf` above, use this command.

```sh
printf '%s' "$(sed 's/below 10000/below 20000/' agent/controller/compact/task.txt)" > "$task"
```

The Python check compares every byte of `core.elf` against the chosen template
with that [task](../../proofs/Harness/Spec/Controller/Edition.lean) at file
offset `0x2255`. It also compares the exact first HTTP request body, including
the fields added by the service. Supply that JSON file to a relay that checks
the first request. The file contains the task in clear text.

### Direct deployment

Set `kernel` and `service` to the images built for the same
direct network profile. Put the
service and stock tools beside the generated controller. The following
commands build and verify a disk without a token and contact no AWS service.
Use a fresh run name in place of `task-direct` for a repeat check.

```sh
cp -- "$service" "$out/service.elf"
cp -- build/agent/compact/tools.elf "$out/tools.elf"
env -u RELAY_TOKEN_FILE -u PROVIDER_KEY_FILE DISK_ONLY=1 \
  bash deploy/aws.sh task-direct "$kernel" "$out" \
  --template compact --task "$task"
```

The disk builder compares the entire staged controller against the template
and task before reading a token. Omit both task options to accept only stock
controllers. Supplying just one fails. Keep the original task file available for the
serial check on a live run. Treat the disk and staged inputs as private.

With independent measurements of the four files, run the full check after
building the proofs.

```sh
python3 -IB audit/deployments/check.py \
  --files "$kernel" "$out/service.elf" "$out/tools.elf" "$out/core.elf" \
  --sha256 "$kernel_sha256" "$service_sha256" "$tools_sha256" "$controller_sha256" \
  --template compact --task "$task" --request "$out/initial-request.json"
```

The Lean checker receives the four measured images and the original task
bytes through standard input. It constructs the controller for that task and
layout and compares the entire file. Without task options the checker accepts
only the two stock controllers. Use the measured hash of your generated
controller, which changes with the padded task.

## Preparing private relay images

Use a fresh private output directory outside the source tree. The inputs
are the normal `agent/build.sh` output, a public 525-byte DER issuer for
`relay.internal` and a JSON route. Include exactly `host` set to
`relay.internal`, `provider_port` set to 8787, `guest_ip` and `provider_ip`
as distinct addresses in the same RFC 1918 block, and `router_mac` as
six colon-separated hexadecimal octets for a nonzero unicast next hop.
Authenticate the issuer independently. Keep the token out of the profile
and the image directory. The service reads `/secret/api_token` at run time
using system call 36.

```sh
bash agent/service/service.sh "$PRIVATE_DIR/client" --network "$NETWORK_JSON" \
  --relay-issuer-der "$ISSUER_DER"
python3 -IB deploy/relay-images.py "$PRIVATE_DIR/images" --programs build/agent \
  --service "$PRIVATE_DIR/client/service.elf" --network "$NETWORK_JSON" \
  --relay-issuer-der "$ISSUER_DER"
```

The builder keeps the first CA fixed, binds both hostname fields after
linking and compares the complete service file against the requested route,
hostname and issuer. The packager uses the same check, constructs the
matching kernel from the pinned image and verifies the tools and controller
files for each edition.
It writes `kernel.elf`, two program directories and `SHA256SUMS`. Each
directory includes the guest’s exact first HTTP body for the relay to
validate. The stock controller in `compact` uses the prime-counting task,
and the one in `extended` uses the denial task. This step neither contacts
AWS nor starts a relay. Use the separate Lean check above for each measured
deployment.

### Private relay with a custom task

Use the same relay service, issuer and route as above. Pass the original
task file from [Choosing a task](#choosing-a-task) and the selected layout.
Keep `--programs` pointed at the stock build. The packager checks that
template and its tools, then writes one program directory with the custom
controller and its first request.

```sh
images="$PRIVATE_DIR/task-images"
python3 -IB deploy/relay-images.py "$images" --programs build/agent \
  --service "$PRIVATE_DIR/client/service.elf" --network "$NETWORK_JSON" \
  --relay-issuer-der "$ISSUER_DER" --template compact --task "$task"
programs="$images/compact"
python3 -IB audit/deployments/check.py --controller "$programs/core.elf" \
  --template compact --task "$task" --request "$programs/initial-request.json"
env -u RELAY_TOKEN_FILE -u PROVIDER_KEY_FILE DISK_ONLY=1 \
  bash deploy/aws.sh task-relay "$images/kernel.elf" "$programs" \
  --template compact --task "$task"
```

Give the relay this directory’s `initial-request.json`. For the four-file
Lean check, use `kernel="$images/kernel.elf"` and `out="$programs"` in the
[direct deployment example](#direct-deployment) with independent measurements
of the relay images. In either workflow, use the same template and task file
at every step. For the larger layout, change `compact` to `extended` in the
commands and paths.
