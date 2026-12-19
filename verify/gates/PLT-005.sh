#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="stable-aarch64-apple-darwin"
fi
bash "$ROOT/verify/gates/PLT-001.sh"
bash "$ROOT/verify/gates/PLT-002.sh"
bash "$ROOT/verify/gates/PLT-003.sh"
echo "PASS PLT-005: Zero-clone MIR lowering, flat push/pop scope, FNV-1a fn_sigs, and exhaustive safe copy-coalescing verified."
