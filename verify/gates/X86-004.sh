#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [X86-004]: Zero-Python Native `raisin bench` & `raisin table --verify` + P1-03 Hardened driver.c
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[X86-004] 1. Verifying legacy Python bench/table scripts are deleted..."
for py in \
  "$ROOT/targets/x86_backend/bench_suite/run_bench.py" \
  "$ROOT/targets/x86_backend/bench_suite/render_grand_table.py"; do
  if [[ -e "$py" ]]; then
    echo "FAIL: legacy Python script still exists: $py" >&2
    exit 1
  fi
done
if find "$ROOT/targets/x86_backend" -name '*.py' -not -path '*/target/*' | grep -q .; then
  echo "FAIL: Python file found under targets/x86_backend/" >&2
  exit 1
fi

echo "[X86-004] 2. Auditing P1-03 hardening in driver.c (isfinite, 4MiB parity, odd tails, canary, ABBA)..."
DRV="$ROOT/targets/x86_backend/bench_suite/driver.c"
grep -q '!isfinite' "$DRV"
grep -q 'NW_4M' "$DRV"
grep -q '65537' "$DRV"
grep -q '131075' "$DRV"
grep -q 'CANARY' "$DRV"
grep -q 'abba_interleaved' "$DRV"

echo "[X86-004] 3. Building & running raisin_x86 unit tests (incl. bench & table suites)..."
cargo test --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
BIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

echo "[X86-004] 4. Verifying fail-closed CLI parsing on bench & table..."
set +e
"$BIN" bench --unknown-flag >/dev/null 2>&1; EC_B=$?
"$BIN" table --unknown-flag >/dev/null 2>&1; EC_T=$?
set -e
if [[ "$EC_B" -ne 2 || "$EC_T" -ne 2 ]]; then
  echo "FAIL: bench/table unknown flags must exit 2 (got bench=$EC_B table=$EC_T)" >&2
  exit 1
fi

echo "[X86-004] 5. Verifying all B2..B6 .rsn workloads prove inline theorems & compile to ET_REL..."
"$BIN" prove "$ROOT/benchmarks/workloads" >/dev/null
TMP_DIR="$(mktemp -d /tmp/raisin_x86_004.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT
for wl in b2_physics b3_checksum b4_arena_lz b5_raytrace b6_exprc; do
  "$BIN" build "$ROOT/benchmarks/workloads/${wl}.rsn" -o "$TMP_DIR/${wl}.o" --emit obj --opt O3 --cpu avx512 --xray >/dev/null
done

echo "[X86-004] 6. Running native raisin bench (--suite b7 on macOS, --suite exec+b7 on Linux x86-64)..."
if [[ "$(uname -s)" == "Linux" && "$(uname -m)" == "x86_64" ]]; then
  "$BIN" bench --repo-root "$ROOT" --cpu auto --suite exec --tag x86_004_smoke --out-json "$TMP_DIR/bench_smoke.json" --xray-md "$TMP_DIR/xray.md" >/dev/null
  grep -q '"abba_interleaved": true' "$TMP_DIR/bench_smoke.json"
  grep -q '"crc32c_4m_hex"' "$TMP_DIR/bench_smoke.json"
else
  "$BIN" bench --repo-root "$ROOT" --cpu avx512 --suite b7 --tag x86_004_mac --out-json "$TMP_DIR/b7_smoke.json" >/dev/null
  grep -q '"passed":1000' "$TMP_DIR/b7_smoke.json"
fi

echo "[X86-004] 7. Running native raisin table --verify & --lint-file..."
"$BIN" table \
  --input "Raisin NGP-Boost R3 (50.165 AVX-512)=$ROOT/verify/bench_ngp_r3_50_165.json" \
  --input "Raisin NGP-Boost R3 (50.55 AVX2)=$ROOT/verify/bench_ngp_r3_50_55.json" \
  --peer "50.165=$ROOT/verify/bench_ngp_r3_50_165.json" \
  --rattle-antt "$ROOT/verify/rattle_antt_50_165.json" \
  --formal-json "$ROOT/verify/ngp_boost/oracle_r3.json" \
  --verify \
  --out "$TMP_DIR/grand_table_smoke.md" >/dev/null
"$BIN" table --lint-file "$TMP_DIR/grand_table_smoke.md" >/dev/null

echo "[X86-004] PASS: Zero-Python native bench/table & P1-03 driver verified."
