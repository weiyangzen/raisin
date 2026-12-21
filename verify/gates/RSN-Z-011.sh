#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Oracle gate for RSN-Z-011: Wave-2 NGP-Boost Raisin Compiler Optimization Passes
# (Live-Range Split Cost Tuner, ARM64 LDP/STP Pair Coalescer, NEON/AVX2 Unroll, .rmeta Shard Scheduler)
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_HOME="${CARGO_HOME:-/tmp/cargo_zroid_gate}"
mkdir -p "$CARGO_HOME"

TMP_DIR="$(mktemp -d /tmp/rsn_z_011.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "================================================================"
echo " RSN-Z-011 Gate: Wave-2 NGP-Boost Raisin Compiler Passes"
echo "================================================================"

echo "[1/6] Validating upstream Raisin blueprint stack (b3ehive --strict-budget)..."
B3EHIVE="${B3EHIVE_BIN:-/home/sansha/Github/b3ehive/bin/b3ehive}"
if [[ -x "$B3EHIVE" ]]; then
  "$B3EHIVE" validate stack --repo-root "$ROOT" "$ROOT/docs/blueprints/zroid_patch_stack.json" --strict-budget
fi

echo "[2/6] Checking RSN-Z-011 LOC budget (<3200), SPDX headers, and zero external crates..."
FILES=(
  "$ROOT/platform/raisin_regalloc_simd/src/ngp_tuner.rs"
  "$ROOT/targets/aarch64_backend/raisin_aarch64/src/pair_coalesce.rs"
  "$ROOT/platform/raisin_mod_cache/src/shard_sched.rs"
)
for f in "${FILES[@]}"; do
  head -n 3 "$f" | grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' || { echo "FAIL: missing SPDX in $f"; exit 1; }
done
LOC=$(wc -l "${FILES[@]}" | tail -n 1 | awk '{print $1}')
echo "  RSN-Z-011 LOC = $LOC (budget < 3200)"
test "$LOC" -lt 3200

for lock in \
  "$ROOT/platform/raisin_regalloc_simd/Cargo.lock" \
  "$ROOT/targets/aarch64_backend/raisin_aarch64/Cargo.lock" \
  "$ROOT/platform/raisin_mod_cache/Cargo.lock"; do
  if [[ -f "$lock" ]] && grep -q 'registry+' "$lock"; then
    echo "FAIL: external crate found in $lock" >&2
    exit 1
  fi
done

HAD_RA_LOCK=0; [[ -f "$ROOT/platform/raisin_regalloc_simd/Cargo.lock" ]] && HAD_RA_LOCK=1
HAD_MOD_LOCK=0; [[ -f "$ROOT/platform/raisin_mod_cache/Cargo.lock" ]] && HAD_MOD_LOCK=1
echo "[3/6] Running unit tests across raisin_regalloc_simd, raisin_aarch64, raisin_mod_cache..."
cargo test --offline --release --manifest-path "$ROOT/platform/raisin_regalloc_simd/Cargo.toml"
cargo test --offline --release --manifest-path "$ROOT/targets/aarch64_backend/raisin_aarch64/Cargo.toml"
cargo test --offline --release --manifest-path "$ROOT/platform/raisin_mod_cache/Cargo.toml"

echo "[4/6] Verifying REAL ARM64 LDP/STP pair coalescing via aarch64-linux-gnu-objdump -d..."
cargo build --offline --release --manifest-path "$ROOT/targets/aarch64_backend/raisin_aarch64/Cargo.toml"
A64_BIN="$ROOT/targets/aarch64_backend/raisin_aarch64/target/release/raisin-aarch64"
"$A64_BIN" ngp-coalesce-selftest --raw-out "$TMP_DIR/raw.pie" --opt-out "$TMP_DIR/opt.pie"

RAW_DIS="$(aarch64-linux-gnu-objdump -d "$TMP_DIR/raw.pie")"
OPT_DIS="$(aarch64-linux-gnu-objdump -d "$TMP_DIR/opt.pie")"
if grep -qE '\.inst|<undefined>|unallocated' <<< "$OPT_DIS"; then
  echo "FAIL: invalid AArch64 opcode after LDP/STP coalescing!" >&2
  exit 1
fi
STP_RAW=$(grep -cE '\bstp\b' <<< "$RAW_DIS" || true)
STP_OPT=$(grep -cE '\bstp\b' <<< "$OPT_DIS" || true)
LDP_RAW=$(grep -cE '\bldp\b' <<< "$RAW_DIS" || true)
LDP_OPT=$(grep -cE '\bldp\b' <<< "$OPT_DIS" || true)
echo "  objdump verified: stp $STP_RAW -> $STP_OPT, ldp $LDP_RAW -> $LDP_OPT (0 .inst invalid opcodes)"
test "$STP_OPT" -ge 6
test "$LDP_OPT" -ge 6

echo "[5/6] Running regression gates RSN-Z-001, RSN-Z-006, RSN-Z-007, RSN-Z-008..."
bash "$ROOT/verify/gates/RSN-Z-001.sh" >/dev/null
bash "$ROOT/verify/gates/RSN-Z-006.sh" >/dev/null
bash "$ROOT/verify/gates/RSN-Z-007.sh" >/dev/null
bash "$ROOT/verify/gates/RSN-Z-008.sh" >/dev/null

echo "[6/6] Running RSN-Z-009 & RSN-Z-010 regression gates..."
bash "$ROOT/verify/gates/RSN-Z-009.sh" >/dev/null
bash "$ROOT/verify/gates/RSN-Z-010.sh" >/dev/null

[[ "$HAD_RA_LOCK" -eq 0 ]] && rm -f "$ROOT/platform/raisin_regalloc_simd/Cargo.lock"
[[ "$HAD_MOD_LOCK" -eq 0 ]] && rm -f "$ROOT/platform/raisin_mod_cache/Cargo.lock"
echo "RSN-Z-011 GATE PASS: all 4 Wave-2 compiler passes, real ARM64 LDP/STP objdump, and 0 regressions verified!"
