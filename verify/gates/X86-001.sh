#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
if [[ "$(uname -sm)" == "Darwin arm64" ]] && [[ -z "${RUSTUP_TOOLCHAIN:-}" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
fi
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT/targets/x86_backend/raisin_x86"
cargo test --quiet
cargo build --release --quiet
echo "PASS X86-001: raisin_x86 direct x86-64/AVX2/AVX-512 EVEX assembler, ELF64 writer, and raisin CLI built & verified."
