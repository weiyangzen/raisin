#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [VER-006]: Lean 4.29 v0.4 Soundness + Negative Counterexamples, Extended Conformance, >=112 Regression Twins & >=56 Live Pass Mutants
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[VER-006] 1. Checking MITNC SPDX headers, zero sorry/axiom, zero Python & zero external crates..."
for f in \
  "$ROOT/formal/Specs/V04Soundness.lean" \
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

TMP_DIR="$(mktemp -d /tmp/raisin_ver_006.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[VER-006] 2. Building Lean 4.29 formal library (incl. Specs.V04Soundness + Specs.TypedCoverage) & auditing axioms..."
(cd "$ROOT/formal" && lake build > "$TMP_DIR/lake.log" 2>&1)
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/lake.log"; then
  echo "FAIL: non-standard axiom detected in lake build output!" >&2
  exit 1
fi

echo "[VER-006] 3. Kernel-verifying V04Ext 10-cell bijection & master_v04_cross_machine_soundness via Lean 4.29..."
cat > "$TMP_DIR/v04_oracle_check.lean" <<'EOF'
import Specs.V04Soundness
import Specs.TypedCoverage
open RaisinFormal.TypedCoverage RaisinFormal.V04Soundness

example :
    [ (V04Cell.inoutScalarWritebackOk,         ⟨"W01", "valid_mut_lvalue",      "inoutCall",     "ok_writeback_kills_fact"⟩, true),
      (V04Cell.inoutAliasRejectErr,            ⟨"W02", "dup_or_immut_or_rval",  "inoutCall",     "err_rejected"⟩,            true),
      (V04Cell.hygienicScopedResolveOk,        ⟨"W03", "distinct_mod_const",    "resolveScoped", "ok_local_shadowed"⟩,       true),
      (V04Cell.orPatternExhaustiveOk,          ⟨"W04", "exhaustive_or_tag",     "matchOr",       "ok_total_result"⟩,         true),
      (V04Cell.osTuiIoLiveBufOk,               ⟨"W05", "effect_io_live_mut",    "checkOsCall",   "ok_syscall"⟩,              true),
      (V04Cell.osTuiPureOrStaleErr,            ⟨"W06", "pure_or_stale_immut",   "checkOsCall",   "err_rejected"⟩,            true),
      (V04Cell.inoutDupAliasPassUnreach,       ⟨"W07", "dup_inout_same_var",    "inoutCall",     "unreachable_ok"⟩,          false),
      (V04Cell.inoutStaleFactLiveUnreach,      ⟨"W08", "inout_mutated_target",  "inoutCall",     "unreachable_fact_valid"⟩,  false),
      (V04Cell.orPatternExhaustiveNoneUnreach, ⟨"W09", "exhaustive_or_tag",     "matchOr",       "unreachable_none"⟩,        false),
      (V04Cell.osTuiPureAcceptedUnreach,       ⟨"W10", "effect_pure",           "checkOsCall",   "unreachable_ok"⟩,          false) ]
    = allCells_V04.map (fun c => (c, cellSpec_V04 c, v04CellReachable c)) := rfl

#check @RaisinFormal.V04Soundness.inout_scalar_writeback_sound
#check @RaisinFormal.V04Soundness.inout_duplicate_alias_rejected
#check @RaisinFormal.V04Soundness.inout_call_kills_caller_fact_sound
#check @RaisinFormal.V04Soundness.inout_buggy_preserve_fact_oob
#check @RaisinFormal.V04Soundness.hygienic_const_shadowing_no_collision
#check @RaisinFormal.V04Soundness.hygienic_imported_fn_sees_own_const
#check @RaisinFormal.V04Soundness.flat_merge_const_collision_fails
#check @RaisinFormal.V04Soundness.or_pattern_exhaustive_total
#check @RaisinFormal.V04Soundness.impl_static_dispatch_refines_direct
#check @RaisinFormal.V04Soundness.or_pattern_missing_variant_unhandled
#check @RaisinFormal.V04Soundness.os_tui_requires_io_and_live_buf
#check @RaisinFormal.V04Soundness.os_tui_reset_invalidates_stdin_buf
#check @RaisinFormal.V04Soundness.os_tui_buggy_skip_uaf_reads_freed
#check @RaisinFormal.TypedCoverage.master_v04_cross_machine_soundness
#print axioms RaisinFormal.TypedCoverage.master_v04_cross_machine_soundness
#print axioms RaisinFormal.V04Soundness.inout_scalar_writeback_sound
#print axioms RaisinFormal.V04Soundness.hygienic_const_shadowing_no_collision
#print axioms RaisinFormal.V04Soundness.or_pattern_exhaustive_total
#print axioms RaisinFormal.V04Soundness.os_tui_requires_io_and_live_buf
EOF
(cd "$ROOT/formal" && lake env lean "$TMP_DIR/v04_oracle_check.lean" > "$TMP_DIR/v04_oracle.log" 2>&1)
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/v04_oracle.log"; then
  echo "FAIL: non-standard axiom in v04_oracle_check.lean!" >&2
  exit 1
fi

echo "[VER-006] 4. Running raisin_verify unit tests & building release binary..."
cargo test --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
cargo build --release --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
VBIN="$ROOT/targets/formal_verify/raisin_verify/target/release/raisin-verify"

echo "[VER-006] 5. Running extended Rust <-> Lean 4.29 conformance (0 mismatches, >=16 v0.4 vectors, >=164 cells)..."
"$VBIN" conformance --formal-dir="$ROOT/formal" --json-out="$TMP_DIR/conformance.json" >/dev/null
grep -q '"status": "PASS"' "$TMP_DIR/conformance.json"
grep -q '"mismatches": \[\]' "$TMP_DIR/conformance.json"
V04_CONF="$(awk -F: '/"v04_conformance_cases"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/conformance.json")"
TOT_CELLS="$(awk -F: '/"total_manifest_cells"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/conformance.json")"
if [[ "${V04_CONF:-0}" -lt 16 || "${TOT_CELLS:-0}" -lt 164 ]]; then
  echo "FAIL: expected v04_conformance_cases>=16 & total_manifest_cells>=164 (got $V04_CONF / $TOT_CELLS)" >&2
  exit 1
fi

echo "[VER-006] 6. Running raisin-verify regression (>=112 cases + >=59 disk twin pairs)..."
"$VBIN" regression --tests-dir "$ROOT/tests" --json-out "$TMP_DIR/regression.json" >/dev/null
grep -q '"status": "PASS"' "$TMP_DIR/regression.json"
REG_PASS="$(awk -F: '/"regression_passed"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/regression.json")"
TWIN_PASS="$(awk -F: '/"disk_twins_passed"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/regression.json")"
if [[ "${REG_PASS:-0}" -lt 112 || "${TWIN_PASS:-0}" -lt 59 ]]; then
  echo "FAIL: expected regression_passed>=112 & disk_twins_passed>=59 (got reg=$REG_PASS twins=$TWIN_PASS)" >&2
  exit 1
fi

echo "[VER-006] 7. Running raisin-verify mutate (>=56 live pass mutants, 0 survivors) & score (100.00)..."
"$VBIN" mutate --repo-root "$ROOT" --json-out "$TMP_DIR/mutate.json" >/dev/null
grep -q '"status": "PASS"' "$TMP_DIR/mutate.json"
MUT_KILLED="$(awk -F: '/^  "killed":/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/mutate.json")"
if [[ "${MUT_KILLED:-0}" -lt 56 ]]; then
  echo "FAIL: expected killed>=56, got $MUT_KILLED" >&2
  exit 1
fi
grep -q '"survivors": 0' "$TMP_DIR/mutate.json"

"$VBIN" score --repo-root "$ROOT" --skip-lean --json-out "$TMP_DIR/score.json" >/dev/null
grep -q '"oracle_passed": true' "$TMP_DIR/score.json"
grep -q '"composite_score": 100.00' "$TMP_DIR/score.json"

echo "[VER-006] 8. Ensuring regression gate VER-005 (and VER-001..VER-004) remain green..."
bash "$ROOT/verify/gates/VER-005.sh" >/dev/null

echo "[VER-006] PASS: Lean 4.29 v0.4 proofs (0 sorry) + $V04_CONF v0.4 conformance vectors ($TOT_CELLS cells) + $REG_PASS/$REG_PASS twins ($TWIN_PASS disk) + $MUT_KILLED/$MUT_KILLED live pass mutants (0 survivors) + 100.00 score!"
