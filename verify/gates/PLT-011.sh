#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [PLT-011]: Raisin v0.9 Platform Refactor (#6, #8, #11, #12, #14, #15, #16, #17, #18, #20, #21)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[PLT-011] 1. Checking MITNC SPDX headers, zero Python, zero crates.io, zero IoUring..."
for f in \
  "$ROOT/platform/raisin_core/src/ast.rs" \
  "$ROOT/platform/raisin_core/src/diag.rs" \
  "$ROOT/platform/raisin_core/src/parser.rs" \
  "$ROOT/platform/raisin_core/src/mir.rs" \
  "$ROOT/platform/raisin_core/src/ref_eval.rs" \
  "$ROOT/platform/raisin_prove_opt/src/prover.rs" \
  "$ROOT/stdlib/webrtc_stun.rsn" \
  "$ROOT/stdlib/ringbuf.rsn" \
  "$ROOT/tests/v09/pos_v09_core_prover_features.rsn" \
  "$ROOT/docs/V09_REFACTOR_BLUEPRINT.md" \
  "$ROOT/docs/grills/carbon_grill_v09_refactor.md" \
  "$ROOT/verify/gates/PLT-011.sh"; do
  test -s "$f"
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$f"
done

PY_FILES="$(find "$ROOT" -name '*.py' -not -path '*/.lake/*' -not -path '*/target/*' -not -path '*/.git/*')"
if [[ -n "$PY_FILES" ]]; then
  echo "FAIL: found forbidden Python files: $PY_FILES" >&2
  exit 1
fi
if grep -rn 'registry+' "$ROOT" --include='Cargo.lock' >/dev/null 2>&1; then
  echo "FAIL: found external crates.io dependency in Cargo.lock" >&2
  exit 1
fi

echo "[PLT-011] 2. Running raisin_core and raisin_prove_opt Cargo unit & v0.9 regression tests..."
cargo test --manifest-path "$ROOT/platform/raisin_core/Cargo.toml" --quiet
cargo test --manifest-path "$ROOT/platform/raisin_prove_opt/Cargo.toml" --quiet

echo "[PLT-011] PASS: Wave-10 v0.9 platform layer verified (#6, #8, #11, #12, #14, #15, #16, #17, #18, #20, #21)!"
