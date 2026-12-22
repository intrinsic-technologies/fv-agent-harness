#!/usr/bin/env bash
# Boot the kernel and the three harness programs once on an AWS EC2 bare-metal server
# (c6i.metal, the only hardware the kernel supports) and record the serial console.
#
#   bash deploy/aws.sh NAME KERNEL PROGRAMS [--template compact|extended --task FILE]
#
#   NAME      a new label for this run: lower-case letters, digits and "-"
#   KERNEL    the kernel image, for example kernel/artifacts/kernel-aws-metal.elf
#   PROGRAMS  a directory with service.elf, tools.elf and core.elf,
#             for example build/agent/compact
#
# By default only the two stock controllers are accepted. For a custom core.elf,
# supply its layout and the original UTF-8 task file. Keep the file available
# through serial verification. Its content is sent to the provider as part of
# the user message, including padding spaces. Keep credentials out of the task.
#
# The script
#   1. checks all four images against the proof inputs and builds a GRUB boot disk,
#   2. uploads the disk as a temporary EBS snapshot and AMI,
#   3. starts one server from it, with the guest address that is built into the kernel
#      image and without a public address,
#   4. records the serial console and verifies all four GRUB measurements,
#   5. terminates the server and deletes the AMI and the snapshot. This also happens when
#      a step fails or you press Ctrl-C.
#
# THIS COSTS MONEY. The script starts a billable bare-metal server and stores a small
# snapshot for the length of the run. The run takes about four minutes. The script then
# waits until the server has shut down, which takes about 15 minutes for bare metal.
#
# Required: the AWS CLI with credentials for your account (set up as you normally do, for
# example with AWS_PROFILE), and these three variables. The script contains no account
# details of its own.
#   AWS_REGION             region of the subnet
#   AWS_SUBNET_ID          a subnet that contains the guest address and has it free
#   AWS_SECURITY_GROUP_ID  a security group that allows only the traffic you intend
# The account must allow the EC2 serial console (aws ec2 enable-serial-console-access).
#
# Optional:
#   RELAY_TOKEN_FILE   file with a short-lived API token for your relay. Keep the
#                      provider's own credentials on the relay.
#   PROVIDER_KEY_FILE  file with the provider's API token for a direct deployment
#   WATCH_SECONDS      console window in seconds, including boot (default 180)
#                      Teardown follows even if the task is still running.
#   DISK_ONLY=1        build and check the boot disk, then stop. Makes no AWS call.
#
# Set at most one token path. The token goes on the disk and temporary snapshot
# only as GRUB module 2, which backs /secret/api_token. Supply 1 to 1024 bytes
# from [A-Za-z0-9._-] with an optional final LF or CRLF, which is removed.
# With neither option the service gets no startup token.
# GRUB still loads module 2 with one reserved NUL byte, an invalid token.
#
# Local tools: bash, python3, grub-mkimage 2.12 or newer with the i386-pc modules
# (package grub-pc-bin), sfdisk, mtools, and for the AWS steps aws, ssh and ssh-keygen.
set -euo pipefail
umask 077
export LC_ALL=C AWS_PAGER=""

boot_usage() {
  echo "usage: bash deploy/aws.sh NAME KERNEL PROGRAMS [--template compact|extended --task FILE]" >&2
  exit 2
}
(( $# == 3 || $# == 7 )) || boot_usage
[[ $1 =~ ^[a-z0-9][a-z0-9-]{0,40}$ ]] || boot_usage
NAME=$1 KERNEL=$2 PROGRAMS=$3
task_args=()
if (( $# == 7 )); then
  [[ $4 == --template && $6 == --task ]] || boot_usage
  task_args=(--template="$5" --task="$7")
fi
ROOT=$(cd "$(dirname "$0")/.." && pwd)
OUT="$ROOT/build/aws/$NAME"
TAG="fv-agent-harness-$NAME"
WATCH=${WATCH_SECONDS:-180}
UART=mmio,ea600000   # the serial port of c6i.metal, where the kernel also writes its report
BLOCK=524288         # block size of the EBS direct APIs
say() { printf '%s %s\n' "$(date -u +%T)" "$*"; }
if [[ "${DISK_ONLY:-0}" != 1 ]]; then
  REGION=${AWS_REGION:?Set AWS_REGION to the region of the subnet}
  SUBNET=${AWS_SUBNET_ID:?Set AWS_SUBNET_ID to a subnet that contains the guest address}
  GROUP=${AWS_SECURITY_GROUP_ID:?Set AWS_SECURITY_GROUP_ID to the security group of the server}
  for tool in aws ssh ssh-keygen; do
    command -v "$tool" > /dev/null || { echo "Missing $tool" >&2; exit 1; }
  done
fi

if [[ -v RELAY_TOKEN_FILE && -v PROVIDER_KEY_FILE ]]; then
  echo "Set at most one of RELAY_TOKEN_FILE and PROVIDER_KEY_FILE" >&2
  exit 2
fi

mkdir -p "$ROOT/build/aws"
mkdir "$OUT" || { echo "Choose a NAME that has not been used: $OUT exists" >&2; exit 2; }

# ---- 1. Boot inputs ----
B="$OUT/boot"
# A failed assembly can leave a partial disk or a credential module behind.
trap 'rm -rf -- "$B" "$OUT/disk.img" "$OUT/grub.cfg" "$OUT/core.img"' EXIT
mkdir "$B"
cp -- "$KERNEL" "$B/kernel.elf"
for program in service tools core; do cp -- "$PROGRAMS/$program.elf" "$B/$program.elf"; done
# Check the staged executables before reading any credential or provisioning AWS.
python3 -IB "$ROOT/deploy/check-boot.py" "$B" "${task_args[@]}" > "$OUT/boot.sha256"
# The service reads the protected file after checking its network page.
modules=(service.elf tools.elf api_token core.elf)
if [[ -v RELAY_TOKEN_FILE || -v PROVIDER_KEY_FILE ]]; then
  python3 - "${RELAY_TOKEN_FILE-$PROVIDER_KEY_FILE}" "$B/api_token" <<'PY'
import re, sys
from pathlib import Path

# Read at most one byte past the longest valid token plus CRLF.
try:
    with open(sys.argv[1], "rb") as source:
        data = source.read(1024 + 2 + 1)
except OSError:
    sys.exit("Cannot read token file")
match = re.fullmatch(rb"([A-Za-z0-9._-]{1,1024})(?:\r?\n)?", data)
if not match:
    sys.exit("The token must be 1 to 1024 characters from A-Z, a-z, 0-9, '.', '_' and '-'")
Path(sys.argv[2]).write_bytes(match[1])
PY
else
  # Use a nonempty GRUB module for a boot without a token. NUL fails the token alphabet.
  printf '\0' > "$B/api_token"
fi
# The kernel answers only for the guest address in its image (README.md, "Run on AWS").
GUEST_IP=$(python3 -c '
import ipaddress, sys
image = open(sys.argv[1], "rb").read()
print(ipaddress.IPv4Address(int.from_bytes(image[0xd3cc:0xd3d0], "little")))' "$B/kernel.elf")

# ---- 2. Boot disk: GRUB for legacy BIOS and one FAT partition ----
# GRUB waits 40 seconds so that the serial console can attach, prints the SHA-256 of the
# four executables only, and starts the kernel with the programs and protected file.
{
  echo 'set root=(hd0,msdos1)'
  echo "serial --port=$UART --speed=115200 --word=8 --parity=no --stop=1"
  echo 'terminal_output --append serial'
  for wait in 40 35 30 25 20 15 10 5; do
    echo "echo \"GRUB: fv-agent-harness boot disk, booting in $wait s\""
    echo 'sleep 5'
  done
  for file in kernel.elf service.elf tools.elf core.elf; do echo "sha256sum /boot/$file"; done
  echo "multiboot --quirk-modules-after-kernel /boot/kernel.elf tsc_mhz=2900 epoch=$(date -u +%s) seed=$(head -c 32 /dev/urandom | od -An -tx1 | tr -d ' \n')"
  for module in "${modules[@]}"; do echo "module /boot/$module ${module%.*}"; done
  # As GRUB starts a Multiboot kernel it asks the BIOS about the video card. c6i.metal has
  # none, so GRUB would print "error: Can't get controller info." and carry on. Take the
  # serial port out of GRUB's output for that step, and put it back if the kernel did not start.
  echo 'terminal_output console'
  echo 'boot'
  echo 'terminal_output --append serial'
  echo 'echo "GRUB: the kernel did not start"'
} > "$OUT/grub.cfg"
grub-mkimage -O i386-pc -o "$OUT/core.img" -c "$OUT/grub.cfg" -p '(hd0,msdos1)/boot/grub' \
  biosdisk part_msdos fat multiboot boot echo sleep serial terminal terminfo hashsum gcry_sha256
(( $(stat -c %s "$OUT/core.img") < 2046 * 512 )) || { echo "GRUB image too large" >&2; exit 1; }
DISK="$OUT/disk.img" PART="$OUT/disk.img@@$((2048 * 512))"
truncate -s 64M "$DISK"
printf 'label: dos\nstart=2048, type=c, bootable\n' | sfdisk -q "$DISK"
mformat -i "$PART" -F -v FVBOOT -T $((63 * 2048)) -h 64 -s 32 ::
mmd -i "$PART" ::/boot
for file in kernel.elf "${modules[@]}"; do mcopy -i "$PART" "$B/$file" "::/boot/$file"; done
dd if=/usr/lib/grub/i386-pc/boot.img of="$DISK" bs=440 count=1 conv=notrunc status=none
dd if="$OUT/core.img" of="$DISK" bs=512 seek=1 conv=notrunc status=none
# Read every file back out of the disk and compare it byte for byte.
for file in kernel.elf "${modules[@]}"; do mcopy -i "$PART" "::/boot/$file" - | cmp - "$B/$file"; done
(cd "$B" && sha256sum --check --strict --quiet "$OUT/boot.sha256")
rm -f "$OUT/grub.cfg" "$OUT/core.img"   # the configuration holds the kernel's random seed
say "boot disk built; GRUB will print these hashes on the console:"
cat "$OUT/boot.sha256"
if [[ "${DISK_ONLY:-0}" == 1 ]]; then
  trap - EXIT
  say "DISK_ONLY=1: stopping before any AWS call; keep $DISK and the boot inputs private"
  exit 0
fi

# ---- 3. AWS ----
export AWS_DEFAULT_REGION="$REGION"
tags() { echo "ResourceType=$1,Tags=[{Key=Project,Value=fv-agent-harness},{Key=Name,Value=$TAG}]"; }

SNAP='' AMI='' INST='' LAUNCHING=0
cleanup() {
  local rc=$? left='' state=''
  trap - EXIT
  trap '' INT TERM HUP
  set +e
  if (( LAUNCHING )) && [[ -z "$INST" ]]; then   # the launch may have started a server
    INST=$(aws ec2 describe-instances --filters "Name=tag:Name,Values=$TAG" \
      "Name=instance-state-name,Values=pending,running" \
      --query 'Reservations[].Instances[].InstanceId' --output text)
  fi
  if [[ -n "$INST" ]]; then
    aws ec2 terminate-instances --instance-ids $INST > /dev/null || left+=" server:$INST"
  fi
  if [[ -n "$AMI" ]]; then
    aws ec2 deregister-image --image-id "$AMI" > /dev/null || left+=" image:$AMI"
  fi
  if [[ -n "$SNAP" ]]; then
    local deleted=0
    for delay in 0 5 10 20; do
      sleep "$delay"
      aws ec2 delete-snapshot --snapshot-id "$SNAP" > /dev/null 2>&1 && { deleted=1; break; }
    done
    (( deleted )) || left+=" snapshot:$SNAP"
  fi
  rm -rf "$DISK" "$OUT/block" "$OUT/serial-key" "$OUT/serial-key.pub" "$B"
  if [[ -n "$INST" && "$left" != *server* ]]; then
    say "termination requested; waiting for the server to shut down"
    for attempt in $(seq 120); do   # up to 30 minutes
      state=$(aws ec2 describe-instances --instance-ids $INST \
        --query 'Reservations[].Instances[].State.Name' --output text | tr -d '[:space:]')
      [[ -n "$state" && -z "${state//terminated/}" ]] && break
      sleep 15
    done
    [[ -n "$state" && -z "${state//terminated/}" ]] || left+=" server:$INST(${state:-state unknown})"
  fi
  if [[ -n "$left" ]]; then
    say "CLEANUP INCOMPLETE. Check these by hand:$left"
    (( rc )) || rc=5
  elif [[ -n "$INST" ]]; then
    say "server terminated, AMI and snapshot deleted"
  elif [[ -n "$SNAP" ]]; then
    say "no server was started; AMI and snapshot deleted"
  fi
  exit "$rc"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM HUP

# Upload the non-zero blocks of the disk with the EBS direct APIs.
SNAP=$(aws ebs start-snapshot --volume-size 1 --timeout 60 --description "$TAG" \
  --tags "Key=Project,Value=fv-agent-harness" "Key=Name,Value=$TAG" \
  --query SnapshotId --output text)
written=0
for (( i = 0; i < $(stat -c %s "$DISK") / BLOCK; i++ )); do
  dd if="$DISK" of="$OUT/block" bs=$BLOCK skip="$i" count=1 status=none
  cmp -s -n $BLOCK "$OUT/block" /dev/zero && continue
  sum=$(python3 -c 'import base64, hashlib, sys
print(base64.b64encode(hashlib.sha256(open(sys.argv[1], "rb").read()).digest()).decode())' "$OUT/block")
  aws ebs put-snapshot-block --snapshot-id "$SNAP" --block-index "$i" --block-data "$OUT/block" \
    --data-length $BLOCK --checksum "$sum" --checksum-algorithm SHA256 > /dev/null
  written=$((written + 1))
done
aws ebs complete-snapshot --snapshot-id "$SNAP" --changed-blocks-count "$written" > /dev/null
aws ec2 wait snapshot-completed --snapshot-ids "$SNAP"
say "snapshot uploaded ($written blocks)"

AMI=$(aws ec2 register-image --name "$TAG" --description "fv-agent-harness boot disk" \
  --architecture x86_64 --virtualization-type hvm --boot-mode legacy-bios --ena-support \
  --root-device-name /dev/xvda --block-device-mappings \
  "DeviceName=/dev/xvda,Ebs={SnapshotId=$SNAP,VolumeType=gp3,DeleteOnTermination=true}" \
  --tag-specifications "$(tags image)" --query ImageId --output text)

LAUNCHING=1
INST=$(aws ec2 run-instances --client-token "$TAG" --image-id "$AMI" --instance-type c6i.metal \
  --count 1 --network-interfaces \
  "DeviceIndex=0,SubnetId=$SUBNET,Groups=$GROUP,PrivateIpAddress=$GUEST_IP,AssociatePublicIpAddress=false" \
  --metadata-options HttpTokens=required --instance-initiated-shutdown-behavior terminate \
  --tag-specifications "$(tags instance)" "$(tags volume)" \
  --query 'Instances[0].InstanceId' --output text)
say "c6i.metal server requested with guest address $GUEST_IP"
aws ec2 wait instance-running --instance-ids "$INST"
say "server running; attaching the serial console for $WATCH s"

# ---- 4. Serial console ----
ssh-keygen -q -t ed25519 -N '' -f "$OUT/serial-key"
accepted=0
for attempt in $(seq 30); do
  if aws ec2-instance-connect send-serial-console-ssh-public-key --instance-id "$INST" \
       --serial-port 0 --ssh-public-key "file://$OUT/serial-key.pub" --query Success \
       --output text 2> /dev/null | grep -q True; then
    accepted=1
    break
  fi
  sleep 2
done
(( accepted )) || { say "the serial console did not accept the key"; exit 3; }
timeout $((WATCH + 20)) ssh -tt -i "$OUT/serial-key" -o BatchMode=yes -o IdentitiesOnly=yes \
  -o LogLevel=ERROR -o StrictHostKeyChecking=accept-new -o "UserKnownHostsFile=$OUT/known_hosts" \
  -o ServerAliveInterval=15 "$INST.port0@serial-console.ec2-instance-connect.$REGION.aws" \
  < <(sleep "$WATCH") | tee "$OUT/serial.txt" || true
say "console recorded in $OUT/serial.txt"
# A timeout is normal. A missing or different measurement fails the run.
python3 -IB "$ROOT/deploy/check-boot.py" "$B" "${task_args[@]}" --serial "$OUT/serial.txt" |
  cmp - "$OUT/boot.sha256"
say "GRUB measured the four verified deployment images"
