#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [VER-012]: Lean 4.29 v0.10 Soundness (V10Soundness: 24 Public Theorems + Negative Counterexamples,
# >=152 Regression Twins, >=81 Disk Twins, >=84 Live Pass Mutants, 0 Survivors, >=604 Public Lean Theorems, 100.00/100 Score)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[VER-012] 1. Checking MITNC SPDX headers & zero raw sorry/axiom across all formal/Specs/*.lean..."
for f in \
  "$ROOT/formal/Specs/V10Soundness.lean" \
  "$ROOT/targets/formal_verify/raisin_verify/src/regression.rs" \
  "$ROOT/targets/formal_verify/raisin_verify/src/mutate.rs" \
  "$ROOT/verify/gates/VER-012.sh"; do
  test -s "$f"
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

TMP_DIR="$(mktemp -d /tmp/raisin_ver_012.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[VER-012] 2. Building Lean 4.29 V10Soundness & full formal library (0 warnings, 0 sorry, standard axioms only)..."
(cd "$ROOT/formal" && lake build V10Soundness > "$TMP_DIR/lake_v10.log" 2>&1)
if grep -E 'warning: Specs/V10Soundness\.lean|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/lake_v10.log"; then
  echo "FAIL: warning or non-standard axiom detected in V10Soundness build!" >&2
  exit 1
fi
(cd "$ROOT/formal" && lake build > "$TMP_DIR/lake_all.log" 2>&1)
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/lake_all.log"; then
  echo "FAIL: non-standard axiom detected in full lake build!" >&2
  exit 1
fi

echo "[VER-012] 3. Kernel-auditing all 24 V10Soundness theorems & negative counterexamples via Lean 4.29..."
cat > "$TMP_DIR/v10_oracle_check.lean" <<'EOF'
import Specs.V10Soundness
open RaisinFormal.V10Soundness

#check @checked_mul_product_bound_sound
#check @row_major_bound_respects_type_cap
#check @buggy_unchecked_mul_wraps_2pow32_to_zero
#check @buggy_u8_min_phi_forges_overflow_proof
#check @call_contract_skip_mutated_set_sound
#check @extern_value_inout_kill_prevents_stale_oob
#check @buggy_aliasing_sneak_forges_strict_oob
#check @nat_expr_parens_preserve_precedence
#check @nat_expr_2_plus_3_times_4_eq_20
#check @buggy_flat_nat_proves_false_14_eq_20
#check @cmov_pure_int_single_arm_noninterference
#check @typed_inout_store32_preserves_adjacent_canary
#check @buggy_slice_cmov_stale_len_oob
#check @buggy_64bit_inout_store_clobbers_canary
#check @granlund_div_exact_from_error_bound
#check @granlund_div10_exact_all_u64
#check @granlund_rem_identity
#check @granlund_add_indicator_half_exact
#check @bitand_le_mask
#check @rem_pos_lt_divisor
#check @sub_nonneg_from_diff
#check @eq_mask_avx2_split_matches_64b
#check @ctz64_exact_boundaries
#check @blsr_strictly_decreases_nonzero

#print axioms checked_mul_product_bound_sound
#print axioms buggy_unchecked_mul_wraps_2pow32_to_zero
#print axioms buggy_u8_min_phi_forges_overflow_proof
#print axioms call_contract_skip_mutated_set_sound
#print axioms buggy_aliasing_sneak_forges_strict_oob
#print axioms nat_expr_parens_preserve_precedence
#print axioms buggy_flat_nat_proves_false_14_eq_20
#print axioms cmov_pure_int_single_arm_noninterference
#print axioms typed_inout_store32_preserves_adjacent_canary
#print axioms buggy_64bit_inout_store_clobbers_canary
#print axioms granlund_div_exact_from_error_bound
#print axioms granlund_div10_exact_all_u64
#print axioms eq_mask_avx2_split_matches_64b
#print axioms ctz64_exact_boundaries
#print axioms blsr_strictly_decreases_nonzero
EOF
(cd "$ROOT/formal" && lake env lean "$TMP_DIR/v10_oracle_check.lean" > "$TMP_DIR/v10_oracle.log" 2>&1)
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/v10_oracle.log"; then
  echo "FAIL: non-standard axiom in v10_oracle_check.lean!" >&2
  exit 1
fi

echo "[VER-012] 4. Running raisin_verify cargo tests & rebuilding release raisin-verify..."
cargo test --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
cargo build --release --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
VBIN="$ROOT/targets/formal_verify/raisin_verify/target/release/raisin-verify"

echo "[VER-012] 5. Checking raisin-verify regression (>=152, twins>=81), mutate (>=84, 0 survivors), and score (100.00, >=604 Lean thms)..."
"$VBIN" regression --tests-dir "$ROOT/tests" > "$TMP_DIR/regression.json"
REG_PASS="$(awk -F: '/"regression_passed"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/regression.json")"
TWIN_PASS="$(awk -F: '/"disk_twins_passed"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/regression.json")"
if [[ "$REG_PASS" -lt 152 || "$TWIN_PASS" -lt 81 ]]; then
  echo "FAIL: expected regression_passed>=152 & disk_twins_passed>=81 (got reg=$REG_PASS twins=$TWIN_PASS)" >&2
  cat "$TMP_DIR/regression.json" >&2
  exit 1
fi

"$VBIN" mutate --repo-root "$ROOT" > "$TMP_DIR/mutate.json"
MUT_KILL="$(awk -F: '/^  "killed":/{gsub(/[^0-9]/,"",$2); print $2; exit}' "$TMP_DIR/mutate.json")"
MUT_SURV="$(awk -F: '/^  "survivors":/{gsub(/[^0-9]/,"",$2); print $2; exit}' "$TMP_DIR/mutate.json")"
if [[ "$MUT_KILL" -lt 84 || "$MUT_SURV" -ne 0 ]]; then
  echo "FAIL: expected killed>=84 & survivors==0 (got killed=$MUT_KILL survivors=$MUT_SURV)" >&2
  cat "$TMP_DIR/mutate.json" >&2
  exit 1
fi

"$VBIN" score --repo-root "$ROOT" --skip-lean > "$TMP_DIR/score.json"
grep -q '"oracle_passed": true' "$TMP_DIR/score.json"
grep -q '"composite_score": 100.00' "$TMP_DIR/score.json"
grep -q '"axioms_clean": true' "$TMP_DIR/score.json"
LEAN_PUB="$(awk -F: '/"lean_public_theorem_count"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/score.json")"
if [[ "$LEAN_PUB" -lt 604 ]]; then
  echo "FAIL: expected lean_public_theorem_count>=604, got $LEAN_PUB" >&2
  cat "$TMP_DIR/score.json" >&2
  exit 1
fi

echo "[VER-012] PASS: 24 V10Soundness Lean 4.29 theorems (total $LEAN_PUB public), $REG_PASS regressions, $TWIN_PASS disk twins, $MUT_KILL live pass mutants (0 survivors), 100.00/100 score!"
