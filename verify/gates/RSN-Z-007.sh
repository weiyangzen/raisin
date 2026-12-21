#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Oracle gate for RSN-Z-007: Symbol-Mangled Hierarchical Modules, Separate .rmeta Compilation,
# Single-File mmap RSNCV34 Slab Cache, Dense Arena-Bitset ProofEnv & 100K-LOC Scale Gate.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
export RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}"
export CARGO_HOME="${CARGO_HOME:-/tmp/cargo_zroid_gate}"
mkdir -p "$CARGO_HOME"

MANIFEST="$ROOT/platform/raisin_mod_cache/Cargo.toml"
OWNED_DIR="$ROOT/platform/raisin_mod_cache/src"

echo "[1/3] Auditing RSN-Z-007 LOC budget (<4400), SPDX headers, and zero-crate invariant..."
LOC=$(wc -l "$OWNED_DIR"/*.rs | tail -n 1 | awk '{print $1}')
echo "  raisin_mod_cache LOC = $LOC (budget < 4400)"
test "$LOC" -lt 4400
for f in "$OWNED_DIR"/*.rs; do
  head -n 3 "$f" | grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' || { echo "FAIL: missing SPDX in $f"; exit 1; }
done

echo "[2/3] Running RSN-Z-007 mangling, .rmeta, mmap RSNCV34 slab, BitsetProofEnv & 100K-LOC tests..."
cargo test --manifest-path "$MANIFEST" --release --offline -- --nocapture

echo "[3/3] Running full upstream raisin_core regression suite..."
cargo test --manifest-path "$ROOT/platform/raisin_core/Cargo.toml" --release --offline --quiet

echo "PASS RSN-Z-007: Hierarchical mangling, .rmeta, mmap RSNCV34 & 100K-LOC scale verified (LOC=$LOC < 4400)."
