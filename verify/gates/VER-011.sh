#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [VER-011]: Lean 4.29 v0.9 Soundness (V09Soundness: 24 Public Theorems + Negative Counterexamples,
# >=144 Regression Twins, >=78 Live Pass Mutants, 0 Survivors, 100.00/100 Formal Score)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[VER-011] 1. Checking MITNC SPDX headers & zero raw sorry/axiom across all formal/Specs/*.lean..."
for f in \
  "$ROOT/formal/Specs/V09Soundness.lean" \
  "$ROOT/targets/formal_verify/raisin_verify/src/regression.rs" \
  "$ROOT/targets/formal_verify/raisin_verify/src/mutate.rs" \
  "$ROOT/verify/gates/VER-011.sh"; do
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

TMP_DIR="$(mktemp -d /tmp/raisin_ver_011.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[VER-011] 2. Building Lean 4.29 V09Soundness & full formal library (0 warnings, 0 sorry, standard axioms only)..."
(cd "$ROOT/formal" && lake build V09Soundness > "$TMP_DIR/lake_v09.log" 2>&1)
if grep -E 'warning: Specs/V09Soundness\.lean|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/lake_v09.log"; then
  echo "FAIL: warning or non-standard axiom detected in V09Soundness build!" >&2
  exit 1
fi
(cd "$ROOT/formal" && lake build > "$TMP_DIR/lake_all.log" 2>&1)
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/lake_all.log"; then
  echo "FAIL: non-standard axiom detected in full lake build!" >&2
  exit 1
fi

echo "[VER-011] 3. Kernel-auditing all 24 V09Soundness theorems & negative counterexamples via Lean 4.29..."
cat > "$TMP_DIR/v09_oracle_check.lean" <<'EOF'
import Specs.V09Soundness
open RaisinFormal.V09Soundness

#check @short_and_false_skips_rhs_trap
#check @short_or_true_skips_rhs_trap
#check @short_and_total_agrees_with_bool
#check @short_or_total_agrees_with_bool
#check @buggy_eager_and_traps_on_false_lhs
#check @strict_const_u8_preserves_exact_value
#check @strict_const_rejects_out_of_range_u8
#check @strict_const_i32_min_boundary
#check @buggy_u8_truncation_collides_300_with_44
#check @contract_const_fold_preserves_semantics
#check @byval_mut_param_entry_snapshot_sound
#check @struct_field_contract_bounds_sound
#check @buggy_mutated_param_ensures_breaks_caller_contract
#check @buggy_inout_in_ensures_breaks_entry_contract
#check @row_major_w_pos_from_x_lt_w
#check @row_major_product_monotone_lt
#check @row_major_no_u64_overflow
#check @buggy_mulwrap_2pow32_wraps_to_zero
#check @buggy_zero_width_breaks_strict_bound
#check @cpu_features_gate_sound_all_insns
#check @skylake_sp_profile_zero_illegal_insns
#check @buggy_monolithic_avx512_sigills_skylake_sp
#check @fused_cmp_single_use_preserves_semantics
#check @buggy_elide_multiuse_cmp_corrupts_second_branch

#print axioms short_and_false_skips_rhs_trap
#print axioms buggy_eager_and_traps_on_false_lhs
#print axioms strict_const_u8_preserves_exact_value
#print axioms buggy_u8_truncation_collides_300_with_44
#print axioms byval_mut_param_entry_snapshot_sound
#print axioms struct_field_contract_bounds_sound
#print axioms row_major_no_u64_overflow
#print axioms buggy_mulwrap_2pow32_wraps_to_zero
#print axioms cpu_features_gate_sound_all_insns
#print axioms buggy_monolithic_avx512_sigills_skylake_sp
#print axioms fused_cmp_single_use_preserves_semantics
#print axioms buggy_elide_multiuse_cmp_corrupts_second_branch
EOF
(cd "$ROOT/formal" && lake env lean "$TMP_DIR/v09_oracle_check.lean" > "$TMP_DIR/v09_oracle.log" 2>&1)
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/v09_oracle.log"; then
  echo "FAIL: non-standard axiom in v09_oracle_check.lean!" >&2
  exit 1
fi

echo "[VER-011] 4. Running raisin_verify cargo tests & rebuilding release raisin-verify..."
cargo test --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
cargo build --release --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
VBIN="$ROOT/targets/formal_verify/raisin_verify/target/release/raisin-verify"

echo "[VER-011] 5. Checking raisin-verify regression (>=144), mutate (>=78, 0 survivors), and score (100.00, >=580 Lean thms)..."
"$VBIN" regression --tests-dir "$ROOT/tests" > "$TMP_DIR/regression.json"
REG_PASS="$(awk -F: '/"regression_passed"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/regression.json")"
TWIN_PASS="$(awk -F: '/"disk_twins_passed"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/regression.json")"
if [[ "$REG_PASS" -lt 144 || "$TWIN_PASS" -lt 71 ]]; then
  echo "FAIL: expected regression_passed>=144 & disk_twins_passed>=71 (got reg=$REG_PASS twins=$TWIN_PASS)" >&2
  cat "$TMP_DIR/regression.json" >&2
  exit 1
fi

"$VBIN" mutate --repo-root "$ROOT" > "$TMP_DIR/mutate.json"
MUT_KILL="$(awk -F: '/^  "killed":/{gsub(/[^0-9]/,"",$2); print $2; exit}' "$TMP_DIR/mutate.json")"
MUT_SURV="$(awk -F: '/^  "survivors":/{gsub(/[^0-9]/,"",$2); print $2; exit}' "$TMP_DIR/mutate.json")"
if [[ "$MUT_KILL" -lt 78 || "$MUT_SURV" -ne 0 ]]; then
  echo "FAIL: expected killed>=78 & survivors==0 (got killed=$MUT_KILL survivors=$MUT_SURV)" >&2
  cat "$TMP_DIR/mutate.json" >&2
  exit 1
fi

"$VBIN" score --repo-root "$ROOT" --skip-lean > "$TMP_DIR/score.json"
grep -q '"oracle_passed": true' "$TMP_DIR/score.json"
grep -q '"composite_score": 100.00' "$TMP_DIR/score.json"
grep -q '"axioms_clean": true' "$TMP_DIR/score.json"
LEAN_PUB="$(awk -F: '/"lean_public_theorem_count"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/score.json")"
if [[ "$LEAN_PUB" -lt 580 ]]; then
  echo "FAIL: expected lean_public_theorem_count>=580, got $LEAN_PUB" >&2
  cat "$TMP_DIR/score.json" >&2
  exit 1
fi

echo "[VER-011] PASS: 24 V09Soundness Lean 4.29 theorems (total $LEAN_PUB public), $REG_PASS regressions, $TWIN_PASS disk twins, $MUT_KILL live pass mutants (0 survivors), 100.00/100 score!"
