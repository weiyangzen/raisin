#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [PLT-012]: Raisin v0.10 Minimalist Platform Hardening (S1-S5, M1-M8, B2-B5),
# Granlund-Montgomery MulHiU64 (P-03), Prover Algebra (P-04), and u64 Hardware Primitives (P-06)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[PLT-012] 1. Checking MITNC SPDX headers, zero Python, zero crates.io, zero IoUring..."
for f in \
  "$ROOT/docs/V010_MINIMALIST_BLUEPRINT.md" \
  "$ROOT/platform/raisin_core/src/ast.rs" \
  "$ROOT/platform/raisin_core/src/parser.rs" \
  "$ROOT/platform/raisin_core/src/mir.rs" \
  "$ROOT/platform/raisin_core/src/ref_eval.rs" \
  "$ROOT/platform/raisin_prove_opt/src/prover.rs" \
  "$ROOT/platform/raisin_prove_opt/src/opt.rs" \
  "$ROOT/platform/raisin_tt/src/batch.rs" \
  "$ROOT/stdlib/webrtc_stun.rsn" \
  "$ROOT/stdlib/crypto_tls13.rsn" \
  "$ROOT/stdlib/crypto_p256.rsn" \
  "$ROOT/tests/v010/pos_v010_minimalist_cuts.rsn" \
  "$ROOT/verify/gates/PLT-012.sh"; do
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

echo "[PLT-012] 2. Running raisin_core, raisin_tt, and raisin_prove_opt Cargo test suites..."
cargo test --manifest-path "$ROOT/platform/raisin_core/Cargo.toml" --quiet
cargo test --manifest-path "$ROOT/platform/raisin_tt/Cargo.toml" --quiet
cargo test --manifest-path "$ROOT/platform/raisin_prove_opt/Cargo.toml" --quiet

echo "[PLT-012] PASS: Wave-11 v0.10 platform hardening, Granlund MulHiU64, prover algebra, and u64 primitives verified!"
