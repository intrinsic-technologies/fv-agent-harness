# TinyCC for the guest

The tools image installs the compiler as a single executable. In the
guest, `/work/bin/tinycc /work/primes.c` compiles, links and runs the source.
The executable uses the [kernel's syscall ABI](../../kernel/include/abi.h).
Do not run it or its output on the Linux host.

## Build

Run from the repository root on x86-64 Linux. The reference build uses
Ubuntu Clang, LLD and LLVM 18.1.8, with Bash, Python 3, GNU make, tar,
sha256sum, curl and a host C development environment. LLVM's `llvm-ar`,
`llvm-ranlib`, `llvm-objcopy` and `llvm-objdump` must be on PATH.

```sh
bash agent/compiler/build.sh build/compiler
```

The [build](build.sh) verifies the source archive hashes before unpacking.
It caches the archives in `OUT/cache`. For offline builds, set `CC_CACHE`
to a directory containing `tcc.tar.gz` and the official
[musl 1.2.5 release](https://musl.libc.org/releases/musl-1.2.5.tar.gz)
as `musl-1.2.5.tar.gz`. If the upstream download fails, the build tries
[Debian’s copy of the original release](https://deb.debian.org/debian/pool/main/m/musl/musl_1.2.5.orig.tar.gz).
Both downloads and the cache must match the same SHA-256. A digest
mismatch stops the build. The versioned filename keeps the release
archive separate from older caches of the GitHub snapshot.

To check reproducibility with the same toolchain, run a second clean build.

```sh
CC_CACHE="$PWD/build/compiler/cache" bash agent/compiler/build.sh build/compiler-check
cmp build/compiler/tinycc.elf build/compiler-check/tinycc.elf
```

Only `tinycc.elf` goes into the workspace. The build also writes an
unstripped `tinycc.debug` and the instruction check in `tinycc.gate`.
The [notices](licenses/) include [TinyCC’s license](licenses/tinycc-COPYING)
and [upstream README](licenses/tinycc-README), plus [musl’s copyright
notice](licenses/musl-COPYRIGHT). The build copies these from the pinned
archives to the output directory.
Keep the source archives, notices and build inputs with distributed images.
TinyCC is distributed under the GNU Lesser General Public License. To relink
with a modified libtcc, use a separate checkout, replace the TinyCC source
archive and its digest there, then repeat the build.

## What runs

[prepare-tcc.sh](prepare-tcc.sh) configures the upstream TinyCC sources.
[musl-port.py](musl-port.py) adapts musl 1.2.5's x86-64 thread setup and
syscall layer to [syscall.c](syscall.c). [start.S](start.S) supplies
the entry point for both the compiler and its generated programs.

At `fork` the [kernel](../../kernel/src/file.c) excludes both controller
pipe endpoints from the child, including any aliases. The kernel's
[`RoleRights` guarantee](../../proofs/Kernel/Spec/CoveredRun/Roles.lean)
restricts those endpoints to their original owners. The tools process
creates a separate pipe for the child's standard output and errors.

Descriptor 0 is already free when [ccrun.c](ccrun.c) starts. The compiler
refreshes the [embedded headers](runtime.py) and
`runtime.o` under `/work/.cc` on every compilation. That directory must
be writable. TinyCC links one source file with the runtime into a static
x86-64 ELF at the guest's 4 GiB base. A successful link leads to `execve`
of `/work/.cc/last.elf` in the same child. Compilation errors return
diagnostics without running an earlier program. The tools process captures
both output streams and the child's exit status.

The `api` list in [build.sh](build.sh) selects the supported libc subset.
It includes formatted output, file reads, allocation, strings and sorting.
Some declarations in the musl headers have no linked implementation.
There is no interactive stdin, dynamic linking or thread support. Generated
programs run with the tools child's filesystem permissions. They can
change the workspace and can hang.
