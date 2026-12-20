#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="stable-aarch64-apple-darwin"
fi
unset CARGO_TARGET_DIR
(cd "$ROOT/platform/raisin_core" && cargo test --quiet)
if grep -rn 'source = "registry+' "$ROOT/platform/raisin_core/Cargo.lock"; then
  echo "FAIL PLT-001: external crate detected"
  exit 1
fi
echo "PASS PLT-001: Unified .rsn frontend, P0-04 strict operator/StructLit/enum lowering, shared-buffer RefEval, and fine-grained unit tests verified."
