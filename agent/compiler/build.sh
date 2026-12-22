#!/usr/bin/env bash
# Build TinyCC and its runtime for the custom guest ABI on an x86-64 Linux host.
set -euo pipefail
umask 077
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
here="$(cd "$(dirname "$0")" && pwd)"
if (( $# != 1 )); then
    echo "usage: agent/compiler/build.sh OUT" >&2
    exit 2
fi
mkdir -p "$1"
out="$(cd "$1" && pwd)"
cache=${CC_CACHE:-$out/cache}
mkdir -p "$cache"
cache="$(cd "$cache" && pwd)"
work="$(mktemp -d "$out/.compiler.XXXXXXXX")"
trap 'rm -rf -- "$work"' EXIT
cd "$work"
unpack() {
    local name=$1 url=$2 sha=$3 file="$cache/$1.tar.gz"
    if [[ ! -f $file ]]; then
        local -a fetch=(curl -qfsSL --proto '=https' --proto-redir '=https'
                        --connect-timeout 10 --max-time 120 -o "$work/$name.tar.gz")
        if [[ -z ${4:-} ]]; then
            "${fetch[@]}" --retry 2 "$url"
        elif ! "${fetch[@]}" "$url"; then
            # A network failure can use another copy of the same release.
            # A checksum mismatch below always stops the build.
            echo "Retrying $name from $4" >&2
            "${fetch[@]}" --retry 2 "$4"
        fi
        echo "$sha  $work/$name.tar.gz" | sha256sum -c -
        mv "$work/$name.tar.gz" "$file"
    fi
    echo "$sha  $file" | sha256sum -c -
    mkdir -p "$name"
    tar -xzf "$file" --strip-components=1 --no-same-owner --no-same-permissions -C "$name"
}
unpack tcc https://codeload.github.com/TinyCC/tinycc/tar.gz/3d75aa81765c1231b00a54249e3febb3619f0fb0 \
    06acd940a72fae3a1e36becdda72b150e0796fe8c1f80396f0807168376ff5e2
unpack musl-1.2.5 https://musl.libc.org/releases/musl-1.2.5.tar.gz \
    a9a118bbe84d8764da0ea0d28b3ab3fae8477fc7e4085d90102b8596fc7c75e4 \
    https://deb.debian.org/debian/pool/main/m/musl/musl_1.2.5.orig.tar.gz
mv musl-1.2.5 musl
python3 "$here/musl-port.py" musl
bash "$here/prepare-tcc.sh" tcc
flags=(-Os -fPIC -ffunction-sections -fdata-sections -fno-stack-protector
       -fno-asynchronous-unwind-tables -Wa,-mrelax-relocations=no)
(
    cd musl
    ./configure --disable-shared --disable-wrapper --prefix=../sysroot \
        CC=clang AR=llvm-ar RANLIB=llvm-ranlib CFLAGS="${flags[*]}" >configure.log
    make -s -j"${JOBS:-8}" lib/libc.a install-headers
)
includes=(-nostdinc -isystem "$work/sysroot/include" -Itcc)
clang "${flags[@]}" "${includes[@]}" -c tcc/libtcc.c -o libtcc.o
clang "${flags[@]}" -c "$here/start.S" -o start.o

# Link the program startup code and the supported libc subset into one
# relocatable object. TinyCC adds this object before the user's source file.
clang "${flags[@]}" "${includes[@]}" -c tcc/lib/va_list.c -o va_list.o
api=(_start __va_arg printf fprintf snprintf puts putchar stdout stderr
     fopen fgets fclose perror
     calloc malloc realloc free atoi strtol exit abort strlen strcmp strcpy strncmp
     memcpy memmove memset memcmp strchr strstr qsort)
ld.lld -r --gc-sections "${api[@]/#/-u}" start.o va_list.o musl/lib/libc.a -o runtime.o
python3 "$here/runtime.py" >runtime.h
clang "${flags[@]}" "${includes[@]}" -I. -I"$here/../../kernel/include" -c "$here/ccrun.c" -o ccrun.o

# This image has no dynamic segment. Keep musl's hidden weak _DYNAMIC
# reference within PC-relative reach. The kernel passes an empty aux vector.
ld.lld -nostdlib -static -no-pie --image-base=0x100000000 --gc-sections --no-relax \
    --defsym=_DYNAMIC=0x100000000 -z max-page-size=4096 -z noexecstack \
    -o tinycc.debug start.o ccrun.o libtcc.o musl/lib/libc.a
llvm-objcopy -S tinycc.debug tinycc.elf
python3 "$here/../../kernel/gate_elf.py" --mode user tinycc.elf >tinycc.gate
tail -1 tinycc.gate
mkdir -p "$out/licenses"
cp tcc/COPYING "$out/licenses/tinycc-COPYING"
cp tcc/README "$out/licenses/tinycc-README"
cp musl/COPYRIGHT "$out/licenses/musl-COPYRIGHT"
sha256sum tinycc.elf
mv tinycc.debug tinycc.elf tinycc.gate "$out/"
