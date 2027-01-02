#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [PLT-029]: Wave-26 Prover Precision & Soundness (#57/#58/#59) + Non-SSA Mid-End
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.rustup/toolchains/stable-aarch64-apple-darwin/bin:$HOME/.cargo/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"

cargo test --manifest-path "$ROOT/platform/raisin_core/Cargo.toml"
cargo test --manifest-path "$ROOT/platform/raisin_prove_opt/Cargo.toml"
cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml"
RAISIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

"$RAISIN" test "$ROOT/tests/v150/prover_midend"
"$RAISIN" test "$ROOT/stdlib/random.rsn"
"$RAISIN" test "$ROOT/stdlib"
echo "[PLT-029] PASS: #57/#58/#59 prover contracts, negative twins (else-NaN & wrapped-guard), non-SSA verify_mir/GVN/LocalDSE/ConstFloat & full stdlib verified!"
