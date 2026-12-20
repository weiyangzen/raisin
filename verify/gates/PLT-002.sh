#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="stable-aarch64-apple-darwin"
fi
unset CARGO_TARGET_DIR
(cd "$ROOT/platform/raisin_prove_opt" && cargo test --quiet)
if grep -rn 'source = "registry+' "$ROOT/platform/raisin_prove_opt/Cargo.lock"; then
  echo "FAIL PLT-002: external crate detected"
  exit 1
fi
echo "PASS PLT-002: Prover P0-01..03 alias/arena fixes, P1-06 DBM parity, P1-08 authenticated cache, and P2 isolated O2/O3 optimizer passes verified."
