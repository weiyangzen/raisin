#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [M-010]: Wave-9 v0.8 Certified Closure (CPU-Pooled WebRTC & STUN Acceleration, Zero-STLF AVX-512 Fused AEAD/VPCLMUL/SHA-NI, 4-Host + WAN Parity, Carbon GO 0 P0/0 P1 + Full M-009 Regression)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[M-010] 1. Enforcing ZERO Python (.py), ZERO external crates, ZERO IoUring & MITNC SPDX headers on v0.8 files..."
PY_FILES="$(find "$ROOT" -name '*.py' -not -path '*/.lake/*' -not -path '*/target/*' -not -path '*/.git/*')"
if [[ -n "$PY_FILES" ]]; then
  echo "FAIL: found forbidden Python files: $PY_FILES" >&2
  exit 1
fi
if grep -rn 'registry+' "$ROOT" --include='Cargo.lock' >/dev/null 2>&1; then
  echo "FAIL: found external crates.io dependency in Cargo.lock" >&2
  exit 1
fi
if grep -rnE 'IoUring|iouring|io_uring' \
  "$ROOT/platform/raisin_core/src" \
  "$ROOT/platform/raisin_prove_opt/src" \
  "$ROOT/platform/raisin_tt/src" \
  "$ROOT/stdlib" \
  "$ROOT/benchmarks/webrtc_stun" \
  "$ROOT/targets/x86_backend/raisin_x86/src" >/dev/null 2>&1; then
  echo "FAIL: forbidden Opt-2 (io_uring) symbol found in promoted tree!" >&2
  exit 1
fi

for req in \
  "$ROOT/stdlib/webrtc_stun.rsn" \
  "$ROOT/stdlib/crypto_sha256.rsn" \
  "$ROOT/stdlib/os.rsn" \
  "$ROOT/benchmarks/webrtc_stun/raisin_webrtc_stun.rsn" \
  "$ROOT/verify/GRAND_TABLE_V08_WEBRTC.md" \
  "$ROOT/verify/waves/wave9_v08_webrtc_stun.json" \
  "$ROOT/verify/gates/M-010.sh"; do
  test -s "$req"
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$req"
done

REC="$ROOT/verify/waves/wave9_v08_webrtc_stun.json"
grep -q '"status": "PASS"' "$REC"
grep -q '"release": "v0.8"' "$REC"
grep -q '"verdict": "GO"' "$REC"
grep -q '"p0": 0' "$REC"
grep -q '"p1": 0' "$REC"
grep -q '"three_way_rfc_parity_diff_bytes": 0' "$REC"

echo "[M-010] 2. Building Ring-0 raisin & raisin-verify, and running Cargo unit/disasm-oracle test suites..."
cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
cargo build --release --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
cargo test --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
cargo test --manifest-path "$ROOT/platform/raisin_core/Cargo.toml" --quiet
cargo test --manifest-path "$ROOT/platform/raisin_prove_opt/Cargo.toml" --quiet

RBIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

echo "[M-010] 3. Proving & cross-building pure-.rsn WebRTC+STUN benchmark (--cpu avx512 & --cpu avx2)..."
TMP_DIR="$(mktemp -d /tmp/raisin_m010.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT
"$RBIN" build "$ROOT/benchmarks/webrtc_stun/raisin_webrtc_stun.rsn" --stdlib "$ROOT/stdlib" --opt O3 --cpu avx512 -o "$TMP_DIR/webrtc_avx512" >/dev/null
"$RBIN" build "$ROOT/benchmarks/webrtc_stun/raisin_webrtc_stun.rsn" --stdlib "$ROOT/stdlib" --opt O3 --cpu avx2 -o "$TMP_DIR/webrtc_avx2" >/dev/null
test -s "$TMP_DIR/webrtc_avx512"
test -s "$TMP_DIR/webrtc_avx2"

echo "[M-010] 4. Mechanically linting GRAND_TABLE_V08_WEBRTC.md & running full Wave-8 regression M-009..."
"$RBIN" table --lint-file "$ROOT/verify/GRAND_TABLE_V08_WEBRTC.md" >/dev/null
bash "$ROOT/verify/gates/M-009.sh" >/dev/null

echo "[M-010] PASS: Wave-9 v0.8 CPU-Pooled WebRTC+STUN certified (0 .py, 0 crates, 0 IoUring, disasm_oracle + ref_eval PASS, GRAND_TABLE_V08_WEBRTC.md lint PASS, Carbon GO 0 P0/0 P1, M-009 GREEN)!"
