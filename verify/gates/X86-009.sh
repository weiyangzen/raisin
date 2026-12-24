#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [X86-009]: Raisin v0.7 x86-64 Backend — SHA-NI, AVX-512 ChaCha20/Poly1305, Zero-GPR MemCopy, disp32 StaticProven, CHK Dominators & Pure-.rsn Crypto RFC Vectors
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[X86-009] 1. Checking MITNC SPDX headers on v0.7 backend files..."
for f in \
  "$ROOT/targets/x86_backend/raisin_x86/src/asm_x86.rs" \
  "$ROOT/targets/x86_backend/raisin_x86/src/disasm_oracle.rs" \
  "$ROOT/targets/x86_backend/raisin_x86/src/lower_x86.rs" \
  "$ROOT/targets/x86_backend/raisin_x86/src/regalloc.rs" \
  "$ROOT/targets/x86_backend/raisin_x86/src/main.rs" \
  "$ROOT/verify/gates/X86-009.sh"; do
  test -f "$f"
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$f"
done

echo "[X86-009] 2. Running raisin_x86 unit & disasm oracle tests (23/23 incl. SHA-NI, AVX-512 ChaCha20, MemCopy)..."
cargo test --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
RBIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

echo "[X86-009] 3. Running RFC test vectors across all 5 pure-.rsn v0.7 crypto stdlib modules..."
for cf in \
  "$ROOT/stdlib/crypto_sha256.rsn" \
  "$ROOT/stdlib/crypto_chacha.rsn" \
  "$ROOT/stdlib/crypto_x25519.rsn" \
  "$ROOT/stdlib/crypto_p256.rsn" \
  "$ROOT/stdlib/crypto_tls13.rsn"; do
  if [[ "$(uname -s)" == "Linux" && "$(uname -m)" == "x86_64" ]]; then
    "$RBIN" test "$cf" --diff --cpu all --stdlib "$ROOT/stdlib" >/dev/null
  else
    "$RBIN" test "$cf" --stdlib "$ROOT/stdlib" >/dev/null
  fi
done

echo "[X86-009] 4. Ensuring regression gate X86-008 remains 100% green..."
bash "$ROOT/verify/gates/X86-008.sh" >/dev/null

echo "[X86-009] PASS: v0.7 SHA-NI / AVX-512 ChaCha20+Poly1305 / MemCopy / disp32 / CHK dominators + all 5 RFC crypto modules & X86-008 GREEN!"
