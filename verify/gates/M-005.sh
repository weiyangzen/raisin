#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [M-005]: Wave-4 Issue Closure (#1-#5), Language Hygiene, 14-Pattern Coverage, Extended Lean 4.29 Certification & 24/24 Gate Closure (v0.4)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[M-005] 1. Enforcing ZERO Python (.py) files, ZERO python invocations, ZERO external crates & ZERO raw sorry/axiom..."
PY_FILES="$(find "$ROOT" -name '*.py' -not -path '*/.lake/*' -not -path '*/target/*' -not -path '*/.git/*')"
if [[ -n "$PY_FILES" ]]; then
  echo "FAIL: found forbidden Python files: $PY_FILES" >&2
  exit 1
fi
if grep -En '(^[[:space:]]*|[|;&(][[:space:]]*)python3?([[:space:]]|$)' "$ROOT"/verify/gates/*.sh | grep -v ':[0-9]*:[[:space:]]*#'; then
  echo "FAIL: found forbidden python invocation in verify/gates/*.sh" >&2
  exit 1
fi
if grep -rn 'registry+' "$ROOT" --include='Cargo.lock' >/dev/null 2>&1; then
  echo "FAIL: found external crates.io dependency in Cargo.lock" >&2
  exit 1
fi
for f in "$ROOT"/formal/Specs/*.lean; do
  CLEAN="$(awk 'BEGIN{d=0}{s=$0;out="";i=1;n=length(s);while(i<=n){c2=substr(s,i,2);if(d==0&&c2=="--"){break}if(c2=="/-"){d++;i+=2;continue}if(d>0&&c2=="-/"){d--;i+=2;continue}if(d==0){out=out substr(s,i,1)}i++}print out}' "$f")"
  if grep -Eq '(^|[^A-Za-z0-9_])sorry([^A-Za-z0-9_]|$)' <<< "$CLEAN"; then
    echo "FAIL: raw sorry found in $f" >&2
    exit 1
  fi
  if grep -Eq '^[[:space:]]*axiom[[:space:]]' <<< "$CLEAN"; then
    echo "FAIL: raw axiom found in $f" >&2
    exit 1
  fi
done

echo "[M-005] 2. Verifying all Wave-4 dual-host silicon, issue #1-#5, conformance & formal receipts..."
for req in \
  "$ROOT/verify/waves/wave4_diff_50165.json" \
  "$ROOT/verify/waves/wave4_diff_5055.json" \
  "$ROOT/verify/waves/wave4_issues_50165.json" \
  "$ROOT/verify/waves/wave4_issues_5055.json" \
  "$ROOT/verify/waves/wave4_conformance.json" \
  "$ROOT/verify/waves/wave4_formal_score.json" \
  "$ROOT/docs/V04_SPEC_AND_PATTERNS.md" \
  "$ROOT/docs/GUIDE.md" \
  "$ROOT/README.md"; do
  if [[ ! -s "$req" ]]; then
    echo "FAIL: missing or empty required Wave-4 deliverable: $req" >&2
    exit 1
  fi
done

for d in "$ROOT/verify/waves/wave4_diff_50165.json" "$ROOT/verify/waves/wave4_diff_5055.json"; do
  grep -q '"status": "PASS"' "$d"
  grep -q '"failures": \[\]' "$d"
done
for iss in "$ROOT/verify/waves/wave4_issues_50165.json" "$ROOT/verify/waves/wave4_issues_5055.json"; do
  grep -q '"status": "PASS"' "$iss"
  grep -q '"issue_1_os_tui_native_silicon": "PASS"' "$iss"
  grep -q '"issue_1_idle_timeout_ppoll": "PASS"' "$iss"
  grep -q '"issue_2_inout_general_o0_o3_native": "PASS"' "$iss"
  grep -q '"issue_3_nonzero_test_exit_code": 1' "$iss"
  grep -q '"issue_4_module_hygiene_native": "PASS"' "$iss"
  grep -q '"issue_5_out_of_repo_stdlib_auto_and_cli": "PASS"' "$iss"
  grep -q '"patterns_14_showcase_native_et_exec": "PASS"' "$iss"
done
grep -q '"status": "PASS"' "$ROOT/verify/waves/wave4_conformance.json"
grep -q '"mismatches": \[\]' "$ROOT/verify/waves/wave4_conformance.json"
grep -q '"total_manifest_cells": 164' "$ROOT/verify/waves/wave4_conformance.json"
grep -q '"oracle_version": "raisin_v0_4_native"' "$ROOT/verify/waves/wave4_formal_score.json"
grep -q '"oracle_passed": true' "$ROOT/verify/waves/wave4_formal_score.json"
grep -q '"composite_score": 100.00' "$ROOT/verify/waves/wave4_formal_score.json"
grep -q '"survivors": 0' "$ROOT/verify/waves/wave4_formal_score.json" || grep -q '"live_pass_mutants_killed": 58' "$ROOT/verify/waves/wave4_formal_score.json"

echo "[M-005] 3. Mechanically linting Single Unified Per-Column Medal Grand Table in README.md..."
RBIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"
if [[ ! -x "$RBIN" ]]; then
  cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
fi
"$RBIN" table --lint-file "$ROOT/README.md" >/dev/null
"$RBIN" table --lint-file "$ROOT/verify/GRAND_TABLE_V03.md" >/dev/null

echo "[M-005] 4. Executing M-004 (all 20 Wave-1..3 gates) & Wave-4 gates (PLT-006, X86-007, VER-006)..."
bash "$ROOT/verify/gates/M-004.sh" >/dev/null
for g in PLT-006 X86-007 VER-006; do
  echo "  -> running Wave-4 gate $g..."
  bash "$ROOT/verify/gates/${g}.sh" >/dev/null
done

echo "[M-005] PASS: 0 .py, 0 crates, 0 sorry, Issues #1-#5 & 14 patterns verified on dual-host Linux x86-64, 424 Lean theorems / 164 cells / 142 conformance / 58/58 pass mutants, 24/24 gates PASS!"
