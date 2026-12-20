#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [M-004]: Wave-3 Dual-Host SOTA Roofline (B1-B10), 3-Stage Self-Hosting Fixed-Point, Extended Lean 4.29 Certification & MITNC-1.0 Release Closure
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[M-004] 1. Enforcing ZERO Python (.py) files, ZERO python invocations, ZERO external crates & ZERO raw sorry/axiom..."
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

echo "[M-004] 2. Verifying all Wave-3 dual-host silicon, bootstrap, conformance & formal receipts..."
for req in \
  "$ROOT/verify/waves/wave3_diff_50165.json" \
  "$ROOT/verify/waves/wave3_diff_5055.json" \
  "$ROOT/verify/waves/wave3_bootstrap_50165.json" \
  "$ROOT/verify/waves/wave3_bootstrap_5055.json" \
  "$ROOT/verify/waves/wave3_conformance.json" \
  "$ROOT/verify/waves/wave3_formal_score.json" \
  "$ROOT/verify/waves/wave3_xray.md" \
  "$ROOT/verify/bench_v03_50_165.json" \
  "$ROOT/verify/bench_v03_50_55.json" \
  "$ROOT/verify/GRAND_TABLE_V03.md" \
  "$ROOT/README.md" \
  "$ROOT/docs/GUIDE.md"; do
  if [[ ! -s "$req" ]]; then
    echo "FAIL: missing or empty required Wave-3 deliverable: $req" >&2
    exit 1
  fi
done

grep -q '"fixedpoint_equal": true' "$ROOT/verify/waves/wave3_bootstrap_50165.json"
grep -q '"external_parity_passed": true' "$ROOT/verify/waves/wave3_bootstrap_50165.json"
grep -q '"fixedpoint_equal": true' "$ROOT/verify/waves/wave3_bootstrap_5055.json"
grep -q '"external_parity_passed": true' "$ROOT/verify/waves/wave3_bootstrap_5055.json"
H165="$(awk -F'"' '/stage2_sha256/{print $4}' "$ROOT/verify/waves/wave3_bootstrap_50165.json")"
H55="$(awk -F'"' '/stage2_sha256/{print $4}' "$ROOT/verify/waves/wave3_bootstrap_5055.json")"
if [[ -z "$H165" || "$H165" != "$H55" ]]; then
  echo "FAIL: cross-host Stage-2 fixed-point SHA256 mismatch (50.165=$H165 vs 50.55=$H55)" >&2
  exit 1
fi
grep -q '"status": "PASS"' "$ROOT/verify/waves/wave3_conformance.json"
grep -q '"mismatches": \[\]' "$ROOT/verify/waves/wave3_conformance.json"
grep -q '"oracle_passed": true' "$ROOT/verify/waves/wave3_formal_score.json"
grep -q '"composite_score": 100.00' "$ROOT/verify/waves/wave3_formal_score.json"
grep -q '"b10_selfhost"' "$ROOT/verify/bench_v03_50_165.json"
grep -q '"b10_selfhost"' "$ROOT/verify/bench_v03_50_55.json"

echo "[M-004] 3. Mechanically verifying Single Unified 18-Column GRAND_TABLE_V03.md & README.md via raisin table..."
RBIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"
if [[ ! -x "$RBIN" ]]; then
  cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
fi
"$RBIN" table --lint-file "$ROOT/verify/GRAND_TABLE_V03.md" >/dev/null
"$RBIN" table --lint-file "$ROOT/README.md" >/dev/null
TMP_GT="$(mktemp /tmp/raisin_gt_v03_check.XXXXXX.md)"
trap 'rm -f "$TMP_GT"' EXIT
"$RBIN" table --schema v03 \
  --input "Raisin v0.3 Wave-3 (50.165 AVX-512)=$ROOT/verify/bench_v03_50_165.json" \
  --input "Raisin v0.3 Wave-3 (50.55 AVX2)=$ROOT/verify/bench_v03_50_55.json" \
  --input "Raisin v0.2 Wave-2 (50.165 AVX-512)=$ROOT/verify/bench_r4_50_165.json" \
  --input "Raisin v0.2 Wave-2 (50.55 AVX2)=$ROOT/verify/bench_r4_50_55.json" \
  --peer "50.165=$ROOT/verify/bench_v03_50_165.json" \
  --peer "50.55=$ROOT/verify/bench_v03_50_55.json" \
  --rattle-antt "$ROOT/verify/rattle_antt_50_165.json" \
  --formal-json "$ROOT/verify/waves/wave3_formal_score.json" \
  --formal-r3 "$ROOT/verify/waves/wave2_formal_score.json" \
  --verify \
  --out "$TMP_GT" >/dev/null
diff -u "$ROOT/verify/GRAND_TABLE_V03.md" "$TMP_GT"

echo "[M-004] 4. Executing M-003 (all 15 Wave-1/2 gates + frozen GRAND_TABLE.md) & Wave-3 gates (PLT-005, X86-005, VER-005, X86-006)..."
bash "$ROOT/verify/gates/M-003.sh" >/dev/null
for g in PLT-005 X86-005 VER-005 X86-006; do
  echo "  -> running Wave-3 gate $g..."
  bash "$ROOT/verify/gates/${g}.sh" >/dev/null
done

echo "[M-004] PASS: 0 .py, 0 crates, 0 sorry, cross-host Stage-2==Stage-3 ($H165), 48/48 pass mutants, GRAND_TABLE_V03 & README verified, 20/20 gates PASS!"
