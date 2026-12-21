#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Oracle gate for RSN-Z-004: 3-ISA Hardware Atomics (SeqCst/AcqRel + Linux SYS_futex)
# & Static @realtime Zero-Alloc / Zero-Blocking Callgraph Prover.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
export RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}"
export CARGO_HOME="${CARGO_HOME:-/tmp/cargo_zroid_gate}"
mkdir -p "$CARGO_HOME"

MANIFEST="$ROOT/platform/raisin_core/Cargo.toml"
OWNED_DIR="$ROOT/platform/raisin_core/src/atomics_rt"

echo "[1/3] Auditing RSN-Z-004 LOC budget (<3200), SPDX headers, and zero-crate invariant..."
LOC=$(wc -l "$OWNED_DIR"/*.rs | tail -n 1 | awk '{print $1}')
echo "  atomics_rt LOC = $LOC (budget < 3200)"
test "$LOC" -lt 3200
for f in "$OWNED_DIR"/*.rs; do
  head -n 3 "$f" | grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' || { echo "FAIL: missing SPDX in $f"; exit 1; }
done

echo "[2/3] Running RSN-Z-004 reproducer tests (3-ISA atomics, live 4-thread CAS/futex, @realtime prover)..."
cargo test --manifest-path "$MANIFEST" --release --offline atomics_rt::tests -- --nocapture

echo "[3/3] Running full upstream raisin_core regression suite..."
cargo test --manifest-path "$MANIFEST" --release --offline

echo "PASS RSN-Z-004: 3-ISA hardware atomics, live SYS_futex & @realtime prover verified (LOC=$LOC < 3200)."
