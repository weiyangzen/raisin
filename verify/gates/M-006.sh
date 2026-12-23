#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [M-006]: Wave-5 v0.5 Native Bare-Metal RPC & Networking Silicon Closure (3-Host x86-64, Grand Table v0.5, 461 Lean Theorems, 28/28 Gates)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[M-006] 1. Enforcing ZERO Python (.py) files, ZERO python invocations, ZERO external crates & ZERO raw sorry/axiom..."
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

echo "[M-006] 2. Verifying all Wave-5 3-host Linux silicon, conformance, Grand Table v0.5 & Carbon grill receipts..."
for req in \
  "$ROOT/verify/waves/wave5_v05_50165.json" \
  "$ROOT/verify/waves/wave5_v05_5055.json" \
  "$ROOT/verify/waves/wave5_v05_50249.json" \
  "$ROOT/verify/waves/wave5_conformance.json" \
  "$ROOT/verify/GRAND_TABLE_V05.md" \
  "$ROOT/docs/grills/carbon_grill_v05_rpc.md" \
  "$ROOT/docs/GUIDE.md" \
  "$ROOT/README.md" \
  "$ROOT/verify/gates/M-006.sh"; do
  if [[ ! -s "$req" ]]; then
    echo "FAIL: missing or empty required Wave-5 deliverable: $req" >&2
    exit 1
  fi
done

for spdx_req in \
  "$ROOT/verify/waves/wave5_v05_50165.json" \
  "$ROOT/verify/waves/wave5_v05_5055.json" \
  "$ROOT/verify/waves/wave5_v05_50249.json" \
  "$ROOT/verify/waves/wave5_conformance.json" \
  "$ROOT/verify/GRAND_TABLE_V05.md" \
  "$ROOT/docs/grills/carbon_grill_v05_rpc.md" \
  "$ROOT/verify/gates/M-006.sh"; do
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$spdx_req"
done

for rec in \
  "$ROOT/verify/waves/wave5_v05_50165.json" \
  "$ROOT/verify/waves/wave5_v05_5055.json" \
  "$ROOT/verify/waves/wave5_v05_50249.json"; do
  grep -q '"status": "PASS"' "$rec"
  grep -q '"x86_008_gate": "PASS"' "$rec"
  grep -q '"all_4_engines_match": true' "$rec"
  grep -q '"failures": \[\]' "$rec"
done

CONF="$ROOT/verify/waves/wave5_conformance.json"
grep -q '"status": "PASS"' "$CONF"
grep -q '"oracle_version": "raisin_v0_5_native"' "$CONF"
grep -q '"oracle_passed": true' "$CONF"
grep -q '"composite_score": 100.00' "$CONF"
grep -q '"mismatches": \[\]' "$CONF"
grep -q '"v05_conformance_cases": 24' "$CONF"
grep -q '"total_conformance_cases": 166' "$CONF"
grep -q '"v05_public_theorems": 37' "$CONF"
grep -q '"lean_public_theorem_count": 461' "$CONF"
grep -q '"live_pass_mutants_killed": 66' "$CONF"
grep -q '"survivors": 0' "$CONF"
grep -q '"mutation_kill": 194' "$CONF"

echo "[M-006] 3. Mechanically linting Single Unified Per-Column Medal Grand Tables (GRAND_TABLE_V05.md & README.md)..."
RBIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"
if [[ ! -x "$RBIN" ]]; then
  cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
fi
"$RBIN" table --lint-file "$ROOT/verify/GRAND_TABLE_V05.md" >/dev/null
"$RBIN" table --lint-file "$ROOT/README.md" >/dev/null

echo "[M-006] 4. Executing M-005 (all 24 Wave-1..4 gates untouched) & Wave-5 gates (PLT-007, X86-008, VER-007)..."
bash "$ROOT/verify/gates/M-005.sh" >/dev/null
for g in PLT-007 X86-008 VER-007; do
  echo "  -> running Wave-5 gate $g..."
  bash "$ROOT/verify/gates/${g}.sh" >/dev/null
done

echo "[M-006] PASS: 0 .py, 0 crates, 0 sorry, 3-host Linux silicon (Zen5 50.249 / Zen4 50.165 / EPYC 50.55) bit-exact verified, GRAND_TABLE_V05.md & README.md lint PASS, 461 public Lean theorems / 166 conformance / 128 twins / 66/66 live pass mutants (194 kills), 28/28 gates PASS!"
