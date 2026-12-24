#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [PLT-009]: Raisin v0.7 Backward Mark-Sweep DCE, Struct SROA, Whole-Program DFE, BE Memory & Pure-.rsn RFC Crypto Stdlib
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[PLT-009] 1. Checking MITNC SPDX headers, Opt-2 (io_uring) exclusion, zero Python & zero external crates..."
for f in \
  "$ROOT/platform/raisin_core/src/mir.rs" \
  "$ROOT/platform/raisin_core/src/ref_eval.rs" \
  "$ROOT/platform/raisin_prove_opt/src/opt.rs" \
  "$ROOT/platform/raisin_prove_opt/src/prover.rs" \
  "$ROOT/stdlib/crypto_sha256.rsn" \
  "$ROOT/stdlib/crypto_chacha.rsn" \
  "$ROOT/stdlib/crypto_x25519.rsn" \
  "$ROOT/stdlib/crypto_p256.rsn" \
  "$ROOT/stdlib/crypto_tls13.rsn" \
  "$ROOT/verify/gates/PLT-009.sh"; do
  test -f "$f"
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$f"
done

if grep -rnE 'IoUring|iouring|io_uring' \
  "$ROOT/platform/raisin_core/src" \
  "$ROOT/platform/raisin_prove_opt/src" \
  "$ROOT/platform/raisin_tt/src" \
  "$ROOT/stdlib" \
  "$ROOT/targets/x86_backend/raisin_x86/src" >/dev/null 2>&1; then
  echo "FAIL: forbidden Opt-2 (io_uring) reference detected in promoted tree!" >&2
  exit 1
fi

if grep -rn 'registry+' "$ROOT" --include='Cargo.lock' >/dev/null 2>&1; then
  echo "FAIL: external crate found in Cargo.lock" >&2
  exit 1
fi

if find "$ROOT" -name '*.py' -not -path '*/target/*' -not -path '*/.lake/*' -not -path '*/.git/*' | grep -q .; then
  echo "FAIL: Python file found in repository" >&2
  exit 1
fi

echo "[PLT-009] 2. Verifying platform unit tests (raisin_core, raisin_prove_opt, raisin_tt)..."
cargo test --manifest-path "$ROOT/platform/raisin_core/Cargo.toml" --quiet
cargo test --manifest-path "$ROOT/platform/raisin_prove_opt/Cargo.toml" --quiet
cargo test --manifest-path "$ROOT/platform/raisin_tt/Cargo.toml" --quiet

echo "[PLT-009] 3. Ensuring regression gate PLT-008 remains 100% green..."
bash "$ROOT/verify/gates/PLT-008.sh" >/dev/null

echo "[PLT-009] PASS: v0.7 DCE/SROA/DFE/BE-mem + 5 pure-.rsn RFC crypto stdlib modules verified & PLT-008 GREEN!"
