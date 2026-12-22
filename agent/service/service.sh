#!/usr/bin/env bash
# Build one reviewed profile. Outputs include its network configuration.
set -euo pipefail
umask 077
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
if (( $# < 3 )); then
    echo "usage: service.sh OUT --network PROFILE [--certs PEM_DIRECTORY] [--relay-issuer-der CA_DER]" >&2
    exit 2
fi
mkdir -p "$1"
out="$(cd "$1" && pwd)"
shift
work="$(mktemp -d "$out/.service.XXXXXXXX")"
trap 'rm -rf -- "$work"' EXIT
python3 "$here/profile.py" "$work" "$@"

version=3.6.8
name="mbedtls-$version.tar.bz2"
url="https://github.com/Mbed-TLS/mbedtls/releases/download/mbedtls-$version/$name"
digest=bc54b818e87f49c0b3281dd85d24adaede0e63b4e822e3fbd49c005a38b9595b
if [[ -n ${MBEDTLS_ARCHIVE:-} ]]; then
    cp -- "$MBEDTLS_ARCHIVE" "$work/$name"
else
    curl -qfsSL --proto '=https' --proto-redir '=https' --retry 2 --max-time 120 \
        "$url" -o "$work/$name"
fi
(cd "$work" && printf '%s  %s\n' "$digest" "$name" | sha256sum -c -)
tar -xf "$work/$name" -C "$work" --no-same-owner --no-same-permissions
lib="$work/mbedtls-$version"
cp "$lib/LICENSE" "$work/mbedtls-LICENSE"
mkdir -p "$work/obj" "$work/tls"
cc=${CC:-clang}
ld=${LD:-ld.lld}
flags=(-target x86_64-unknown-none-elf -Os -ffreestanding -nostdlib -fpie
       -mcmodel=small -mgeneral-regs-only -mno-red-zone -mno-mmx -mno-sse -mno-sse2
       -mno-avx -fno-vectorize -fno-slp-vectorize -fno-jump-tables -fno-stack-protector
       -fno-asynchronous-unwind-tables -fno-builtin -std=c11 -fno-common
       -ffunction-sections -fdata-sections -fstack-usage -DMBEDTLS_CONFIG_FILE='"client_config.h"'
       -nostdinc -isystem "$("$cc" -print-resource-dir)/include" -I"$here/freestanding"
       -I"$lib/include" -I"$lib/library")
printf '%s\0' "$lib"/library/*.c | xargs -0 -n1 -P "${JOBS:-6}" bash -ec '
    src=${!#}
    obj=$1/$(basename "$src" .c).o
    shift
    "$@" -c -o "$obj"
' _ "$work/tls" "$cc" "${flags[@]}"

"$cc" -target x86_64-unknown-none-elf -fno-pie -mcmodel=small -Wall -Werror \
    -c "$here/../lib/crt0.S" -o "$work/obj/crt0.o"
objects=("$work/obj/crt0.o")
flags+=(-I"$work/link" -I"$work" -I"$here" -I"$root/kernel/include" -Wall -Wextra -Werror)
for f in "$here"/{../lib/ulib,net,platform,secure,launch,http,history}.c \
         "$here"/decoder/*.c "$here/main.c"; do
    obj="$work/obj/$(basename "$f" .c).o"
    [[ ! -e $obj ]]
    "$cc" "${flags[@]}" -c "$f" -o "$obj"
    if [[ $f == "$here/launch.c" ]]; then
        "$ld" -r -T "$here/launch.ld" "$obj" -o "$work/obj/startup.o"
        obj="$work/obj/startup.o"
    elif [[ $f == "$here/history.c" ]]; then
        "$ld" -r -T "$here/history.ld" "$obj" -o "$work/obj/ledger.o"
        obj="$work/obj/ledger.o"
    fi
    objects+=("$obj")
done
# Keep full-width GOT entries at the guest's 4 GiB base.
"$ld" --no-relax -nostdlib -static -no-pie --gc-sections -z max-page-size=4096 \
    -z noexecstack -T "$here/../lib/user.ld" -o "$work/service.elf" \
    "${objects[@]}" "$work"/tls/*.o
nm -u "$work/service.elf" > "$work/undefined"
[[ ! -s "$work/undefined" ]]
# Bind and measure the final HTTPS names before checking the deployment ELF.
python3 "$here/measure.py" "$work" "$@" > "$work/service.json"
python3 "$root/kernel/gate_elf.py" --mode user "$work/service.elf" > "$work/service.gate"
grep '^gate_elf.py' "$work/service.gate"
python3 "$root/harness-checks/check_pair.py" --service "$work/service.elf" "$@"
cat "$work/service.json"
for f in client_profile.h policy.h trust.h mbedtls-LICENSE service.gate service.json service.elf; do
    mv "$work/$f" "$out/$f"
done
