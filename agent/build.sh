#!/usr/bin/env bash
# Rebuild the pinned service, controller tasks, and workspaces.
set -euo pipefail
umask 077
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/.." && pwd)"
out=${1:?usage: agent/build.sh OUT}
mkdir -p "$out"
out="$(cd "$out" && pwd)"

pins="$out/pins"
"$here/compiler/build.sh" "$out/compiler"
mkdir -p "$pins/compiler"
cp "$out/compiler/tinycc.elf" "$pins/compiler/"
"$here/service/service.sh" "$pins/synthetic" --network "$here/service/synthetic.json"
"$here/controller/build.sh" "$pins/compact" "$here/controller/compact"
"$here/controller/build.sh" "$pins/extended" "$here/controller/extended"
"$here/tools/build.sh" "$pins/compact" "$here/tools/work" "$out/compiler/tinycc.elf"

cd "$pins"
check_image() {
    awk -v image="$2" '$2 == image {print; count++} END {exit count != 1}' \
        "$root/harness-checks/$1.sha256" | sha256sum --check -
}
check_image images synthetic/service.elf
check_image roles compiler/tinycc.elf
check_image roles compact/core.elf
check_image roles compact/tools.elf
check_image roles extended/core.elf

# PinnedRun selects the controller by edition. Service and tools are fixed.
install_edition() {
    mkdir -p "$out/$1"
    cp synthetic/service.elf compact/tools.elf "$1/core.elf" "$out/$1/"
}
install_edition compact
install_edition extended
python3 "$root/harness-checks/check_images.py" --programs "$out"
