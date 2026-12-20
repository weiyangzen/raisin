#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="stable-aarch64-apple-darwin"
fi
unset CARGO_TARGET_DIR
(cd "$ROOT/tests/rsn_corpus_check" && cargo run --release --quiet -- "$ROOT")
if grep -rn 'source = "registry+' "$ROOT/tests/rsn_corpus_check/Cargo.lock"; then
  echo "FAIL PLT-004: external crate detected"
  exit 1
fi
echo "PASS PLT-004: >=3,000 LOC dogfooded .rsn stdlib & 1-mutation twin corpus compiled, proved, RaisinTT-verified, and RefEval-checked across O0/O2/O3."
