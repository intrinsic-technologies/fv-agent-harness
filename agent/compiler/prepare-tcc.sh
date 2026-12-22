#!/usr/bin/env bash
# The TinyCC source tree is unmodified. Supply its normal build-time configuration.
set -euo pipefail
cd "${1:?usage: prepare-tcc.sh UNPACKED_TINYCC}"
clang -DC2STR conftest.c -o c2str
./c2str include/tccdefs.h tccdefs_.h
cat >config.h <<EOF
#define TCC_VERSION "$(cat VERSION)"
#define CONFIG_TCC_PREDEFS 1
#define CONFIG_TCC_BCHECK 0
#define CONFIG_TCC_BACKTRACE 0
#define CONFIG_TCC_STATIC 1
#define CONFIG_TCC_SEMLOCK 0
EOF
