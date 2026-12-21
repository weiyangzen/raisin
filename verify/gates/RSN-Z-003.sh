#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Oracle gate for RSN-Z-003: Exact @repr(C)/packed/align/[T; N] Kernel-UAPI ABI Layout Engine
# & RaisinTT sizeof/alignof/offsetof Tactics across x86-64 SysV, AArch64 AAPCS64, and RV64 psABI.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
export RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}"
export CARGO_HOME="${CARGO_HOME:-/tmp/cargo_zroid_gate}"
mkdir -p "$CARGO_HOME"

MANIFEST="$ROOT/platform/raisin_core/Cargo.toml"
OWNED_DIR="$ROOT/platform/raisin_core/src/abi_layout"

echo "[1/4] Auditing RSN-Z-003 LOC budget (<3000), SPDX headers, and 3-arch GCC availability..."
LOC=$(wc -l "$OWNED_DIR"/*.rs | tail -n 1 | awk '{print $1}')
echo "  abi_layout LOC = $LOC (budget < 3000)"
test "$LOC" -lt 3000
for f in "$OWNED_DIR"/*.rs; do
  head -n 3 "$f" | grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' || { echo "FAIL: missing SPDX in $f"; exit 1; }
done
for cc in gcc aarch64-linux-gnu-gcc riscv64-linux-gnu-gcc; do
  command -v "$cc" >/dev/null || { echo "FAIL: missing cross-compiler $cc"; exit 1; }
done

echo "[2/4] Running RSN-Z-003 reproducer & live 3-ISA real GCC Linux Kernel UAPI parity tests..."
cargo test --manifest-path "$MANIFEST" --release --offline abi_layout::tests -- --nocapture

echo "[3/4] Running full upstream raisin_core regression suite..."
cargo test --manifest-path "$MANIFEST" --release --offline

echo "[4/4] Verifying zero external crates in raisin_core..."
if [ -f "$ROOT/platform/raisin_core/Cargo.lock" ] && grep -q 'source = "registry+' "$ROOT/platform/raisin_core/Cargo.lock"; then
  echo "FAIL: external crate detected in raisin_core/Cargo.lock"
  exit 1
fi

echo "PASS RSN-Z-003: 3-ISA ABI layout engine & live gcc/aarch64/riscv64 kernel UAPI parity verified (LOC=$LOC < 3000)."
