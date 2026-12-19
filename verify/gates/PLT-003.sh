#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
if [[ "$(uname -sm)" == "Darwin arm64" ]] && [[ -z "${RUSTUP_TOOLCHAIN:-}" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
fi
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT/platform/raisin_tt"
cargo test --quiet
echo "PASS PLT-003: RaisinTT Ring-0 Better-Lean proof kernel + parallel 1,000-thm batch verified."
