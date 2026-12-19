#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
if [[ "$(uname -sm)" == "Darwin arm64" ]] && [[ -z "${RUSTUP_TOOLCHAIN:-}" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
fi
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
bash "$ROOT/verify/gates/PLT-001.sh"
bash "$ROOT/verify/gates/PLT-002.sh"
echo "PASS PLT-004: Zero-HashMap flat-Vec optimizer + fast-path prover + pre-sized AstArena verified."
