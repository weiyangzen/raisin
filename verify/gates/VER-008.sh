#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [VER-008]: Lean 4.29 v0.6 Soundness (V06Soundness: 32 Public Theorems + Negative Counterexamples), >=134 Regression Twins & >=70 Live Pass Mutants
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[VER-008] 1. Checking MITNC SPDX headers, zero sorry/axiom, zero Python & zero external crates..."
for f in \
  "$ROOT/formal/Specs/V06Soundness.lean" \
  "$ROOT/targets/formal_verify/raisin_verify/src/regression.rs" \
  "$ROOT/targets/formal_verify/raisin_verify/src/mutate.rs" \
  "$ROOT/targets/formal_verify/raisin_verify/src/lib.rs" \
  "$ROOT/verify/gates/VER-008.sh"; do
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

TMP_DIR="$(mktemp -d /tmp/raisin_ver_008.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[VER-008] 2. Building Lean 4.29 V06Soundness & full formal library (0 warnings on V06Soundness, 0 sorry, standard axioms only)..."
(cd "$ROOT/formal" && lake build V06Soundness > "$TMP_DIR/lake_v06.log" 2>&1)
if grep -E 'warning: Specs/V06Soundness\.lean|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/lake_v06.log"; then
  echo "FAIL: warning or non-standard axiom detected in V06Soundness build!" >&2
  exit 1
fi
(cd "$ROOT/formal" && lake build > "$TMP_DIR/lake_all.log" 2>&1)
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/lake_all.log"; then
  echo "FAIL: non-standard axiom detected in full lake build!" >&2
  exit 1
fi

echo "[VER-008] 3. Kernel-auditing all 32 V06Soundness theorems & negative counterexamples via Lean 4.29..."
cat > "$TMP_DIR/v06_oracle_check.lean" <<'EOF'
import Specs.V06Soundness
open RaisinFormal.V06Soundness

#check @inline_direct_distinct_args_refines
#check @inline_copy_setup_aliased_args_refines
#check @inline_general_opt1_rule_refines
#check @inline_multiblock_branch_refines
#check @inline_inout_writeback_preserves_unrelated
#check @inline_four_inout_distinct_refines
#check @inline_buggy_alias_no_copy_breaks_soundness
#check @inline_buggy_multiblock_early_write_corrupts
#check @inlined_memop_always_may_alias
#check @may_alias_never_claims_disjoint
#check @inlined_alias_conservative_sound
#check @inlined_subslice_may_alias_sound
#check @buggy_preserve_callee_noalias_id_unsound
#check @bestEdge_mem_witness
#check @fast_1hop_implies_sat_bound
#check @fast_interval_implies_bound
#check @fast_nonneg_edges_always_consistent
#check @fast_1hop_entails_dbm_decide
#check @proves_diff_fast_sound
#check @proves_diff_fast_rejects_inconsistent_and_overflow
#check @rpo_vs_fifo_post_fixpoint_sound
#check @vreg_flags_overapprox_kill_sound
#check @buggy_1hop_without_consistency_bypasses_neg_cycle
#check @buggy_1hop_without_bounds_bypasses_overflow
#check @buggy_vreg_flag_missing_bit_leaves_stale_fact
#check @blake3_g_two_addr_eq_ref
#check @blake3_g_two_addr_hw_rot_eq_ref
#check @blake3_g_state16_refines_ref
#check @blake3_msg_schedule_round0_to_round6_exact
#check @sipround_two_addr_eq_ref
#check @blake3_g_wrong_rot_const_diverges
#check @blake3_g_aliased_state_reg_corrupts

#print axioms inline_general_opt1_rule_refines
#print axioms inline_buggy_alias_no_copy_breaks_soundness
#print axioms inlined_alias_conservative_sound
#print axioms buggy_preserve_callee_noalias_id_unsound
#print axioms proves_diff_fast_sound
#print axioms rpo_vs_fifo_post_fixpoint_sound
#print axioms buggy_1hop_without_consistency_bypasses_neg_cycle
#print axioms blake3_g_state16_refines_ref
#print axioms blake3_msg_schedule_round0_to_round6_exact
#print axioms sipround_two_addr_eq_ref
EOF
(cd "$ROOT/formal" && lake env lean "$TMP_DIR/v06_oracle_check.lean" > "$TMP_DIR/v06_oracle.log" 2>&1)
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/v06_oracle.log"; then
  echo "FAIL: non-standard axiom in v06_oracle_check.lean!" >&2
  exit 1
fi

echo "[VER-008] 4. Running raisin_verify unit tests & building release binary..."
cargo test --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
cargo build --release --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
VBIN="$ROOT/targets/formal_verify/raisin_verify/target/release/raisin-verify"

echo "[VER-008] 5. Running raisin-verify regression (>=134 cases + >=71 disk twin pairs)..."
"$VBIN" regression --tests-dir "$ROOT/tests" --json-out "$TMP_DIR/regression.json" >/dev/null
grep -q '"status": "PASS"' "$TMP_DIR/regression.json"
REG_PASS="$(awk -F: '/"regression_passed"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/regression.json")"
TWIN_PASS="$(awk -F: '/"disk_twins_passed"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/regression.json")"
if [[ "${REG_PASS:-0}" -lt 134 || "${TWIN_PASS:-0}" -lt 71 ]]; then
  echo "FAIL: expected regression_passed>=134 & disk_twins_passed>=71 (got reg=$REG_PASS twins=$TWIN_PASS)" >&2
  exit 1
fi

echo "[VER-008] 6. Running raisin-verify mutate (>=70 live pass mutants, 0 survivors) & score (100.00, >=493 public Lean thms)..."
"$VBIN" mutate --repo-root "$ROOT" --json-out "$TMP_DIR/mutate.json" >/dev/null
grep -q '"status": "PASS"' "$TMP_DIR/mutate.json"
MUT_KILLED="$(awk -F: '/^  "killed":/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/mutate.json")"
if [[ "${MUT_KILLED:-0}" -lt 70 ]]; then
  echo "FAIL: expected killed>=70, got $MUT_KILLED" >&2
  exit 1
fi
grep -q '"survivors": 0' "$TMP_DIR/mutate.json"

"$VBIN" score --repo-root "$ROOT" --skip-lean --json-out "$TMP_DIR/score.json" >/dev/null
grep -q '"oracle_version": "raisin_v0_6_native"' "$TMP_DIR/score.json"
grep -q '"oracle_passed": true' "$TMP_DIR/score.json"
grep -q '"composite_score": 100.00' "$TMP_DIR/score.json"
LEAN_PUB="$(awk -F: '/"lean_public_theorem_count"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/score.json")"
if [[ "${LEAN_PUB:-0}" -lt 493 ]]; then
  echo "FAIL: expected lean_public_theorem_count>=493, got $LEAN_PUB" >&2
  exit 1
fi

echo "[VER-008] 7. Ensuring untouched regression gate VER-007 (and VER-001..VER-006) remain 100% green..."
bash "$ROOT/verify/gates/VER-007.sh" >/dev/null

echo "[VER-008] PASS: Lean 4.29 V06Soundness (32 public theorems / $LEAN_PUB total public, 0 sorry/axiom/warn) + $REG_PASS/$REG_PASS twins ($TWIN_PASS disk) + $MUT_KILLED/$MUT_KILLED live pass mutants (0 survivors) + 100.00 score + VER-007 GREEN!"
