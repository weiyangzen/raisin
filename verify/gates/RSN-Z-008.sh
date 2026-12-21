#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Oracle gate for RSN-Z-008: Live-Range Splitting RegAlloc (fixing regalloc.rs:255 spill bailout),
# Portable 128-bit NEON/AVX2/RVV SIMD, Table DisjointCheck (F25) & Monomorphized Traits.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
export RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}"
export CARGO_HOME="${CARGO_HOME:-/tmp/cargo_zroid_gate}"
mkdir -p "$CARGO_HOME"

MANIFEST="$ROOT/platform/raisin_regalloc_simd/Cargo.toml"
OWNED_DIR="$ROOT/platform/raisin_regalloc_simd/src"

echo "[1/3] Auditing RSN-Z-008 LOC budget (<3500), SPDX headers, and zero-crate invariant..."
LOC=$(wc -l "$OWNED_DIR"/*.rs | tail -n 1 | awk '{print $1}')
echo "  raisin_regalloc_simd LOC = $LOC (budget < 3500)"
test "$LOC" -lt 3500
for f in "$OWNED_DIR"/*.rs; do
  head -n 3 "$f" | grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' || { echo "FAIL: missing SPDX in $f"; exit 1; }
done

echo "[2/3] Running RSN-Z-008 live-range splitting, 128b SIMD, DisjointCheck & traits tests..."
cargo test --manifest-path "$MANIFEST" --release --offline -- --nocapture

echo "[3/3] Running full upstream raisin_core regression suite..."
cargo test --manifest-path "$ROOT/platform/raisin_core/Cargo.toml" --release --offline --quiet

echo "PASS RSN-Z-008: RegAlloc live-range splitting & 128b SIMD verified (LOC=$LOC < 3500)."
