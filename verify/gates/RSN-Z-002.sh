#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Oracle gate for RSN-Z-002: Complete Systems Scalar & Pointer Type System
# (i8/i16/u16/i128/u128, RawPtr<T>, volatile MmioPtr<T>, fixed [T; N], tagged C unions).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
export RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}"
export CARGO_HOME="${CARGO_HOME:-/tmp/cargo_zroid_gate}"
mkdir -p "$CARGO_HOME"

MANIFEST="$ROOT/platform/raisin_core/Cargo.toml"
OWNED_DIR="$ROOT/platform/raisin_core/src/types_sys"

echo "[1/4] Auditing RSN-Z-002 LOC budget (<3200), SPDX headers, and Ring-0 zero-crate invariant..."
LOC=$(wc -l "$OWNED_DIR"/*.rs | tail -n 1 | awk '{print $1}')
echo "  types_sys LOC = $LOC (budget < 3200)"
test "$LOC" -lt 3200
for f in "$OWNED_DIR"/*.rs; do
  head -n 3 "$f" | grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' || { echo "FAIL: missing SPDX in $f"; exit 1; }
done
if [ -f "$ROOT/platform/raisin_core/Cargo.lock" ] && grep -q 'source = "registry+' "$ROOT/platform/raisin_core/Cargo.lock"; then
  echo "FAIL: external crate detected in raisin_core/Cargo.lock"
  exit 1
fi

echo "[2/4] Running RSN-Z-002 reproducer tests (i8..u128, MmioPtr volatile/align, [T; N], tagged unions)..."
cargo test --manifest-path "$MANIFEST" --release --offline types_sys::tests -- --nocapture

echo "[3/4] Running full upstream raisin_core regression suite (all 15+ existing + new tests)..."
cargo test --manifest-path "$MANIFEST" --release --offline

echo "[4/4] Checking downstream raisin_prove_opt & raisin_tt compatibility..."
cargo test --manifest-path "$ROOT/platform/raisin_prove_opt/Cargo.toml" --release --offline --quiet
cargo check --manifest-path "$ROOT/platform/raisin_tt/Cargo.toml" --release --offline --quiet

echo "PASS RSN-Z-002: Complete systems type system verified (LOC=$LOC < 3200, 0 regressions)."
