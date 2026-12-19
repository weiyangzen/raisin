#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="stable-aarch64-apple-darwin"
fi
for d in platform/raisin_core platform/raisin_prove_opt platform/raisin_tt; do
  (cd "$ROOT/$d" && cargo test --quiet)
done
echo "PASS PLT-006: Ring-0 core, interprocedural prover, and RaisinTT soundness hardening verified."
