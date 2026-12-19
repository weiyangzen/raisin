#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
if [[ "$(uname -sm)" == "Darwin arm64" ]] && [[ -z "${RUSTUP_TOOLCHAIN:-}" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
fi
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT/platform/raisin_core"
cargo test --quiet
echo "PASS PLT-001: raisin_core Ring-0 (0 deps) frontend, Auto-SoA MIR, and RefEval verified."
