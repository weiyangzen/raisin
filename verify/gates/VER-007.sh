#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [VER-007]: Lean 4.29 v0.5 Soundness + Negative Counterexamples, Extended Conformance, >=124 Regression Twins & >=62 Live Pass Mutants
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[VER-007] 1. Checking MITNC SPDX headers, zero sorry/axiom, zero Python & zero external crates..."
for f in \
  "$ROOT/formal/Specs/V05Soundness.lean" \
  "$ROOT/formal/Specs/ConformanceRunner.lean" \
  "$ROOT/targets/formal_verify/raisin_verify/src/conformance.rs" \
  "$ROOT/targets/formal_verify/raisin_verify/src/regression.rs" \
  "$ROOT/targets/formal_verify/raisin_verify/src/mutate.rs" \
  "$ROOT/verify/gates/VER-007.sh"; do
  test -f "$f"
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$f"
done

for lf in "$ROOT"/formal/Specs/*.lean; do
  CLEAN="$(awk 'BEGIN{d=0}{s=$0;out="";i=1;n=length(s);while(i<=n){c2=substr(s,i,2);if(d==0&&c2=="--"){break}if(c2=="/-"){d++;i+=2;continue}if(d>0&&c2=="-/"){d--;i+=2;continue}if(d==0){out=out substr(s,i,1)}i++}print out}' "$lf")"
  if grep -Eq '(^|[^A-Za-z0-9_])sorry([^A-Za-z0-9_]|$)' <<< "$CLEAN"; then
    echo "FAIL: raw sorry found in $lf" >&2
    exit 1
  fi
  if grep -Eq '^[[:space:]]*axiom[[:space:]]' <<< "$CLEAN"; then
    echo "FAIL: raw axiom found in $lf" >&2
    exit 1
  fi
done

if grep -q 'registry+' "$ROOT/targets/formal_verify/raisin_verify/Cargo.lock"; then
  echo "FAIL: external crate found in raisin_verify/Cargo.lock" >&2
  exit 1
fi
if find "$ROOT/targets/formal_verify" "$ROOT/formal" -name '*.py' -not -path '*/target/*' -not -path '*/.lake/*' | grep -q .; then
  echo "FAIL: Python file found under targets/formal_verify/ or formal/" >&2
  exit 1
fi
if grep -En '(^[[:space:]]*|[|;&(][[:space:]]*)python3?([[:space:]]|$)' "$ROOT"/verify/gates/*.sh | grep -v ':[0-9]*:[[:space:]]*#' >/dev/null 2>&1; then
  echo "FAIL: forbidden python invocation in verify/gates/*.sh" >&2
  exit 1
fi

TMP_DIR="$(mktemp -d /tmp/raisin_ver_007.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[VER-007] 2. Building Lean 4.29 V05Soundness & full formal library (0 warnings on V05Soundness, 0 sorry, standard axioms only)..."
(cd "$ROOT/formal" && lake build V05Soundness > "$TMP_DIR/lake_v05.log" 2>&1)
if grep -E 'warning: Specs/V05Soundness\.lean|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/lake_v05.log"; then
  echo "FAIL: warning or non-standard axiom detected in V05Soundness build!" >&2
  exit 1
fi
(cd "$ROOT/formal" && lake build > "$TMP_DIR/lake_all.log" 2>&1)
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/lake_all.log"; then
  echo "FAIL: non-standard axiom detected in full lake build!" >&2
  exit 1
fi

echo "[VER-007] 3. Kernel-auditing V05Soundness theorems & negative counterexamples via Lean 4.29..."
cat > "$TMP_DIR/v05_oracle_check.lean" <<'EOF'
import Specs.V05Soundness
open RaisinFormal.V05Soundness

#check @readU16LE_writeU16LE_same
#check @readU16LEAsU32_writeU16LEFromU32_same
#check @readU32LE_writeU32LE_same
#check @readU64LE_writeU64LE_same_v05
#check @readU16LE_writeU16LE_disjoint
#check @readU32LE_writeU32LE_disjoint
#check @readU64LE_writeU64LE_disjoint_v05
#check @readLEWidth_writeLEWidth_disjoint
#check @byteBounds_wrap_safe
#check @v05CheckByteBounds_iff
#check @byteBounds_naive_u64_wrap_unsound
#check @load_u16_le_range_sound
#check @byteMem_overlap_corrupts_witness
#check @rotl32_mod_eq
#check @rotr32_mod_eq
#check @rotl64_mod_eq
#check @rotr64_mod_eq
#check @rot_zero_and_multiple_identity
#check @rot_left_right_inverse
#check @sw_to_hw_rotl_refines
#check @sw_to_hw_rotr_refines
#check @sw_to_hw_rot_total_32_64
#check @rot_unmasked_shift_fails_witness
#check @rot_wrong_direction_witness
#check @mmsg_batch_bounds_safe
#check @mmsg_batch_slot_disjoint
#check @mmsg_recvmmsg_mem_noninterference
#check @mmsg_batch_check_sound
#check @mmsg_len_exceeds_stride_overlaps_next_slot
#check @mmsg_stride_mul_u64_wrap_unsound
#check @v05_io_ops_require_effect_io
#check @v05_mut_ops_require_mut_slice
#check @v05_buf_ops_require_live_gen
#check @v05_arena_reset_invalidates_buf_ops
#check @v05_byte_mem_requires_bounds
#check @v05_effect_mut_uaf_counterexamples
#check @v05_buggy_skip_mut_or_effect_breaks_isolation

#print axioms readLEWidth_writeLEWidth_disjoint
#print axioms byteBounds_naive_u64_wrap_unsound
#print axioms sw_to_hw_rot_total_32_64
#print axioms mmsg_recvmmsg_mem_noninterference
#print axioms mmsg_len_exceeds_stride_overlaps_next_slot
#print axioms v05_io_ops_require_effect_io
#print axioms v05_mut_ops_require_mut_slice
EOF
(cd "$ROOT/formal" && lake env lean "$TMP_DIR/v05_oracle_check.lean" > "$TMP_DIR/v05_oracle.log" 2>&1)
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/v05_oracle.log"; then
  echo "FAIL: non-standard axiom in v05_oracle_check.lean!" >&2
  exit 1
fi

echo "[VER-007] 4. Running raisin_verify unit tests & building release binary..."
cargo test --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
cargo build --release --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
VBIN="$ROOT/targets/formal_verify/raisin_verify/target/release/raisin-verify"

echo "[VER-007] 5. Running extended Rust <-> Lean 4.29 conformance (0 mismatches, >=20 v0.5 vectors, >=160 total)..."
"$VBIN" conformance --formal-dir="$ROOT/formal" --json-out="$TMP_DIR/conformance.json" >/dev/null
grep -q '"status": "PASS"' "$TMP_DIR/conformance.json"
grep -q '"mismatches": \[\]' "$TMP_DIR/conformance.json"
V05_CONF="$(awk -F: '/"v05_conformance_cases"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/conformance.json")"
TOT_CONF="$(awk -F: '/"total_conformance_cases"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/conformance.json")"
if [[ "${V05_CONF:-0}" -lt 20 || "${TOT_CONF:-0}" -lt 160 ]]; then
  echo "FAIL: expected v05_conformance_cases>=20 & total_conformance_cases>=160 (got $V05_CONF / $TOT_CONF)" >&2
  exit 1
fi

echo "[VER-007] 6. Running raisin-verify regression (>=124 cases + >=70 disk twin pairs)..."
"$VBIN" regression --tests-dir "$ROOT/tests" --json-out "$TMP_DIR/regression.json" >/dev/null
grep -q '"status": "PASS"' "$TMP_DIR/regression.json"
REG_PASS="$(awk -F: '/"regression_passed"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/regression.json")"
TWIN_PASS="$(awk -F: '/"disk_twins_passed"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/regression.json")"
if [[ "${REG_PASS:-0}" -lt 124 || "${TWIN_PASS:-0}" -lt 70 ]]; then
  echo "FAIL: expected regression_passed>=124 & disk_twins_passed>=70 (got reg=$REG_PASS twins=$TWIN_PASS)" >&2
  exit 1
fi

echo "[VER-007] 7. Running raisin-verify mutate (>=62 live pass mutants, 0 survivors) & score (100.00)..."
"$VBIN" mutate --repo-root "$ROOT" --json-out "$TMP_DIR/mutate.json" >/dev/null
grep -q '"status": "PASS"' "$TMP_DIR/mutate.json"
MUT_KILLED="$(awk -F: '/^  "killed":/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/mutate.json")"
if [[ "${MUT_KILLED:-0}" -lt 62 ]]; then
  echo "FAIL: expected killed>=62, got $MUT_KILLED" >&2
  exit 1
fi
grep -q '"survivors": 0' "$TMP_DIR/mutate.json"

"$VBIN" score --repo-root "$ROOT" --skip-lean --json-out "$TMP_DIR/score.json" >/dev/null
grep -q '"oracle_passed": true' "$TMP_DIR/score.json"
grep -q '"composite_score": 100.00' "$TMP_DIR/score.json"

echo "[VER-007] 8. Ensuring regression gate VER-006 (and VER-001..VER-005) remain 100% green..."
bash "$ROOT/verify/gates/VER-006.sh" >/dev/null

echo "[VER-007] PASS: Lean 4.29 V05Soundness (37 public theorems, 0 sorry/axiom/warn) + $V05_CONF v0.5 conformance ($TOT_CONF total, 0 mismatches) + $REG_PASS/$REG_PASS twins ($TWIN_PASS disk) + $MUT_KILLED/$MUT_KILLED live pass mutants (0 survivors) + 100.00 score + VER-006 GREEN!"
