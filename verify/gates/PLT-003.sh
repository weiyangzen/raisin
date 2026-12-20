#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="stable-aarch64-apple-darwin"
fi
unset CARGO_TARGET_DIR
(cd "$ROOT/platform/raisin_tt" && cargo test --quiet)
if grep -rn 'source = "registry+' "$ROOT/platform/raisin_tt/Cargo.lock"; then
  echo "FAIL PLT-003: external crate detected"
  exit 1
fi
echo "PASS PLT-003: Deterministic .rsn RaisinTT kernel, P1-05 thread invariance, P1-06 DBM parity, and live Lean 4.29 export verified."
