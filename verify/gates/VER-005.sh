#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [VER-005]: Lean 4.29 v0.3 Soundness + Negative Counterexamples, Extended Conformance, >=96 Regression Twins & >=48 Live Pass Mutants
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[VER-005] 1. Checking MITNC SPDX headers, zero sorry/axiom, zero Python & zero external crates..."
for f in \
  "$ROOT/formal/Specs/V03Soundness.lean" \
  "$ROOT/formal/Specs/TypedCoverage.lean" \
  "$ROOT/formal/Specs/ConformanceRunner.lean" \
  "$ROOT/targets/formal_verify/raisin_verify/src/conformance.rs" \
  "$ROOT/targets/formal_verify/raisin_verify/src/regression.rs" \
  "$ROOT/targets/formal_verify/raisin_verify/src/mutate.rs"; do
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

TMP_DIR="$(mktemp -d /tmp/raisin_ver_005.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[VER-005] 2. Building Lean 4.29 formal library (incl. Specs.V03Soundness + Specs.TypedCoverage) & auditing axioms..."
(cd "$ROOT/formal" && lake build > "$TMP_DIR/lake.log" 2>&1)
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/lake.log"; then
  echo "FAIL: non-standard axiom detected in lake build output!" >&2
  exit 1
fi

echo "[VER-005] 3. Kernel-verifying V03Ext 12-cell bijection & master_v03_cross_machine_soundness via Lean 4.29..."
cat > "$TMP_DIR/v03_oracle_check.lean" <<'EOF'
import Specs.V03Soundness
import Specs.TypedCoverage
open RaisinFormal.TypedCoverage RaisinFormal.V03Soundness

example :
    [ (V03Cell.subSliceAlignedOk,          ⟨"V01", "live_aligned_parent",     "mkSubSlice_aligned", "ok_aligned64_kept"⟩,     true),
      (V03Cell.subSliceUnalignedOk,        ⟨"V02", "live_aligned_parent",     "mkSubSlice_odd",     "ok_aligned64_cleared"⟩,  true),
      (V03Cell.subSliceRejectErr,          ⟨"V03", "oob_or_stale_or_immut",   "mkSubSlice",         "err_rejected"⟩,          true),
      (V03Cell.resetInvalidatesOk,         ⟨"V04", "live_arena_gen",          "resetArena",         "ok_gen_incremented"⟩,    true),
      (V03Cell.sliceAliasRejectErr,        ⟨"V05", "same_root_overlap_inout", "checkAlias",         "err_alias_rejected"⟩,    true),
      (V03Cell.enumExhaustiveOk,           ⟨"V06", "exhaustive_valid_tag",    "matchEnum",          "ok_total_result"⟩,       true),
      (V03Cell.regAllocValidOk,            ⟨"V07", "disjoint_clobber_safe",   "checkRegAlloc",      "ok_linear_scan"⟩,        true),
      (V03Cell.bootCanonEmitOk,            ⟨"V08", "any_sym_perm",            "emitBootElf",        "ok_canonical_elf"⟩,      true),
      (V03Cell.oddOffsetAlignedUnreach,    ⟨"V09", "odd_byte_offset",         "mkSubSlice",         "unreachable_aligned64"⟩, false),
      (V03Cell.overlapAliasPassUnreach,    ⟨"V10", "same_root_overlap_inout", "checkAlias",         "unreachable_ok"⟩,        false),
      (V03Cell.exhaustiveMatchNoneUnreach, ⟨"V11", "exhaustive_valid_tag",    "matchEnum",          "unreachable_none"⟩,      false),
      (V03Cell.syscallRcxValidUnreach,     ⟨"V12", "live_rcx_across_syscall", "checkRegAlloc",      "unreachable_ok"⟩,        false) ]
    = allCells_V03.map (fun c => (c, cellSpec_V03 c, v03CellReachable c)) := rfl

#check @RaisinFormal.V03Soundness.subslice_inbounds_preserves_origin
#check @RaisinFormal.V03Soundness.subslice_reset_invalidates_view
#check @RaisinFormal.V03Soundness.subslice_slice_inout_overlap_rejected
#check @RaisinFormal.V03Soundness.subslice_odd_offset_clears_aligned64
#check @RaisinFormal.V03Soundness.subslice_buggy_preserve_align_faults
#check @RaisinFormal.V03Soundness.subslice_buggy_readonly_alias_corrupts
#check @RaisinFormal.V03Soundness.tagged_union_match_total
#check @RaisinFormal.V03Soundness.tagged_union_missing_variant_unhandled
#check @RaisinFormal.V03Soundness.linear_scan_spill_slots_disjoint
#check @RaisinFormal.V03Soundness.linear_scan_syscall_clobber_preserved
#check @RaisinFormal.V03Soundness.linear_scan_interference_refines_mir
#check @RaisinFormal.V03Soundness.linear_scan_overlapping_interval_corrupts
#check @RaisinFormal.V03Soundness.linear_scan_rcx_across_syscall_corrupts
#check @RaisinFormal.V03Soundness.canonSort_perm_eq
#check @RaisinFormal.V03Soundness.bootstrap_fixedpoint_deterministic
#check @RaisinFormal.V03Soundness.unsorted_emission_breaks_determinism
#check @RaisinFormal.TypedCoverage.master_v03_cross_machine_soundness
#print axioms RaisinFormal.TypedCoverage.master_v03_cross_machine_soundness
#print axioms RaisinFormal.V03Soundness.linear_scan_interference_refines_mir
EOF
(cd "$ROOT/formal" && lake env lean "$TMP_DIR/v03_oracle_check.lean" > "$TMP_DIR/v03_oracle.log" 2>&1)
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/v03_oracle.log"; then
  echo "FAIL: non-standard axiom in v03_oracle_check.lean!" >&2
  exit 1
fi

echo "[VER-005] 4. Running raisin_verify unit tests & building release binary..."
cargo test --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
cargo build --release --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
VBIN="$ROOT/targets/formal_verify/raisin_verify/target/release/raisin-verify"

echo "[VER-005] 5. Running extended Rust <-> Lean 4.29 conformance (0 mismatches, >=24 v0.3 vectors)..."
"$VBIN" conformance --formal-dir="$ROOT/formal" --json-out="$TMP_DIR/conformance.json" >/dev/null
grep -q '"status": "PASS"' "$TMP_DIR/conformance.json"
grep -q '"mismatches": \[\]' "$TMP_DIR/conformance.json"
V03_CONF="$(awk -F: '/"v03_conformance_cases"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/conformance.json")"
TOT_CELLS="$(awk -F: '/"total_manifest_cells"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/conformance.json")"
if [[ "${V03_CONF:-0}" -lt 24 || "${TOT_CELLS:-0}" -lt 154 ]]; then
  echo "FAIL: expected v03_conformance_cases>=24 & total_manifest_cells>=154 (got $V03_CONF / $TOT_CELLS)" >&2
  exit 1
fi

echo "[VER-005] 6. Running raisin-verify regression (>=96 cases + >=51 disk twin pairs)..."
"$VBIN" regression --tests-dir "$ROOT/tests" --json-out "$TMP_DIR/regression.json" >/dev/null
grep -q '"status": "PASS"' "$TMP_DIR/regression.json"
REG_PASS="$(awk -F: '/"regression_passed"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/regression.json")"
TWIN_PASS="$(awk -F: '/"disk_twins_passed"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/regression.json")"
if [[ "${REG_PASS:-0}" -lt 96 || "${TWIN_PASS:-0}" -lt 51 ]]; then
  echo "FAIL: expected regression_passed>=96 & disk_twins_passed>=51 (got reg=$REG_PASS twins=$TWIN_PASS)" >&2
  exit 1
fi

echo "[VER-005] 7. Running raisin-verify mutate (>=48 live pass mutants, 0 survivors) & score (100.00)..."
"$VBIN" mutate --repo-root "$ROOT" --json-out "$TMP_DIR/mutate.json" >/dev/null
grep -q '"status": "PASS"' "$TMP_DIR/mutate.json"
MUT_KILLED="$(awk -F: '/^  "killed":/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/mutate.json")"
if [[ "${MUT_KILLED:-0}" -lt 48 ]]; then
  echo "FAIL: expected killed>=48, got $MUT_KILLED" >&2
  exit 1
fi
grep -q '"survivors": 0' "$TMP_DIR/mutate.json"

"$VBIN" score --repo-root "$ROOT" --skip-lean --json-out "$TMP_DIR/score.json" >/dev/null
grep -q '"oracle_passed": true' "$TMP_DIR/score.json"
grep -q '"composite_score": 100.00' "$TMP_DIR/score.json"

echo "[VER-005] 8. Ensuring regression gates VER-001..VER-004 remain green..."
bash "$ROOT/verify/gates/VER-001.sh" >/dev/null
bash "$ROOT/verify/gates/VER-002.sh" >/dev/null
bash "$ROOT/verify/gates/VER-003.sh" >/dev/null
bash "$ROOT/verify/gates/VER-004.sh" >/dev/null

echo "[VER-005] PASS: Lean 4.29 v0.3 proofs (0 sorry) + $V03_CONF v0.3 conformance vectors + $REG_PASS/$REG_PASS twins ($TWIN_PASS disk) + $MUT_KILLED/$MUT_KILLED live pass mutants (0 survivors) + 100.00 score!"
