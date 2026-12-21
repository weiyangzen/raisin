#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Oracle gate for RSN-Z-005: Lexical ArenaScope Deterministic SYS_munmap Epilogue Lowering
# & Live Linux 100,000-Iteration /proc/self/maps VMA Conservation Verifier.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
export RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}"
export CARGO_HOME="${CARGO_HOME:-/tmp/cargo_zroid_gate}"
mkdir -p "$CARGO_HOME"

MANIFEST="$ROOT/platform/raisin_core/Cargo.toml"
OWNED_DIR="$ROOT/platform/raisin_core/src/arena_drop"

echo "[1/4] Auditing RSN-Z-005 LOC budget (<2200), SPDX headers, and Ring-0 zero-crate invariant..."
LOC=$(wc -l "$OWNED_DIR"/*.rs | tail -n 1 | awk '{print $1}')
echo "  arena_drop LOC = $LOC (budget < 2200)"
test "$LOC" -lt 2200
for f in "$OWNED_DIR"/*.rs; do
  head -n 3 "$f" | grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' || { echo "FAIL: missing SPDX in $f"; exit 1; }
done
if [ -f "$ROOT/platform/raisin_core/Cargo.lock" ] && grep -q 'source = "registry+' "$ROOT/platform/raisin_core/Cargo.lock"; then
  echo "FAIL: external crate detected in raisin_core/Cargo.lock"
  exit 1
fi

echo "[2/4] Running RSN-Z-005 reproducer tests + single-threaded live 100,000-iter VMA soak..."
cargo test --manifest-path "$MANIFEST" --release --offline arena_drop::tests -- --nocapture --test-threads=1

echo "[3/4] Running full upstream raisin_core regression suite..."
cargo test --manifest-path "$MANIFEST" --release --offline

echo "[4/4] Verifying x86 backend compiles cleanly against updated raisin_core..."
cargo check --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --release --offline --quiet

echo "PASS RSN-Z-005: Lexical ArenaScope SYS_munmap lowering & 100K-iter live VMA conservation verified (LOC=$LOC < 2200)."
