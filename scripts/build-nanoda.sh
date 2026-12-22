#!/usr/bin/env bash
# Build the pinned external checker in the caller's temporary directory.
# Lean 4.36.0 ships Nanoda 0.4.17, which exhausts its expression index on these proofs.
set -euo pipefail
cd "$(dirname "$0")/.."
read -r rev sha256 < <(python3 - <<'PY'
import tomllib
with open("PINS.toml", "rb") as f:
    pin = tomllib.load(f)["nanoda"]
print(pin["rev"], pin["sha256"])
PY
)
cd "${1:?expected a temporary directory}"
curl -fsSL --retry 3 "https://codeload.github.com/ammkrn/nanoda_lib/tar.gz/$rev" -o nanoda.tar.gz
echo "$sha256  nanoda.tar.gz" | sha256sum --check
tar -xzf nanoda.tar.gz --strip-components=1

# Lake 4.36 writes the checker config without stack_size_bytes. Nanoda
# explicitly sizes each worker, so the shell stack limit has no effect on
# those threads. Set only this option in the temporary CLI, leaving the
# pinned checker library and Lake's other settings unchanged.
python3 - <<'PYTHON'
from pathlib import Path

cli = Path("src/main.rs")
source = cli.read_text()
load = "    let cfg = Config::try_from(config_path)?;\n"
if source.splitlines(keepends=True).count(load) != 1:
    raise SystemExit("Unexpected Nanoda CLI configuration loader")
stack = "    let cfg = Config { stack_size_bytes: 1 << 30, ..cfg };\n"
cli.write_text(source.replace(load, load + stack))
PYTHON

# Without Cargo, install Rust for this build. Keep Rust out of the user's home directory.
if ! command -v cargo >/dev/null; then
  [[ $(uname -sm) == 'Linux x86_64' ]] || { echo 'Install Cargo to build Nanoda' >&2; exit 1; }
  export RUSTUP_HOME="$PWD/rustup" CARGO_HOME="$PWD/cargo"
  export PATH="$CARGO_HOME/bin:$PATH"
  curl -fsSL --retry 3 https://static.rust-lang.org/rustup/archive/1.29.4/x86_64-unknown-linux-gnu/rustup-init -o rustup-init
  echo 'dd881cd289f588cae10e098b675fe77e2dc66cba7246a2ef2381f33a0f363c13  rustup-init' | sha256sum --check
  chmod +x rustup-init
  ./rustup-init -y --no-modify-path --profile minimal --default-toolchain 1.91.1
fi

cargo build --release --locked --bin nanoda_bin --target-dir "$PWD/target"
