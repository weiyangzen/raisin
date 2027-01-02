#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [PLT-031]: Wave-27 Full stdlib/blas.rsn Level 1/2/3 Roofline Overhaul,
#                 O3 Constant-Trip Loop Unrolling, Small-Array SROA, `inout [T; N]` Inlining,
#                 and `check_alloc` LoopHint Liveness Hygiene.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="/opt/homebrew/bin:$HOME/.cargo/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-stable-aarch64-apple-darwin}"
fi

# 1. Run platform unit tests (raisin_core check_alloc + raisin_prove_opt opt/unroll/SROA/prover)
cargo test --manifest-path "$ROOT/platform/raisin_core/Cargo.toml"
cargo test --manifest-path "$ROOT/platform/raisin_prove_opt/Cargo.toml"

# 2. Rebuild release `raisin` and verify stdlib/blas.rsn + tests/v160/blas_roofline/
cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml"
X86="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

BLAS_OUT="$("$X86" test "$ROOT/stdlib/blas.rsn" --stdlib "$ROOT/stdlib" --no-cache --json)"
grep -q '"status": "PASS"' <<<"$BLAS_OUT"

V16_OUT="$("$X86" test "$ROOT/tests/v160/blas_roofline/test_v160_blas.rsn" --stdlib "$ROOT/stdlib" --no-cache --json)"
grep -q '"status": "PASS"' <<<"$V16_OUT"

echo "[PLT-031] PASS: Full BLAS L1/L2/L3 roofline + O3 unroll/SROA/inout-inline + stdlib/blas.rsn + tests/v160/blas_roofline verified!"
