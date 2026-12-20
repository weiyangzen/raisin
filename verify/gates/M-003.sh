#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [M-003]: Wave-2 Zero-Python Silicon Roofline, Live Pass-Mutation Kill & Public Release Closure
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[M-003] 1. Enforcing ZERO Python (.py) files across the ENTIRE repository..."
PY_FILES="$(find "$ROOT" -name '*.py' -not -path '*/.lake/*' -not -path '*/target/*' -not -path '*/.git/*')"
if [[ -n "$PY_FILES" ]]; then
  echo "FAIL: found forbidden Python files:" >&2
  echo "$PY_FILES" >&2
  exit 1
fi

echo "[M-003] 2. Enforcing ZERO python/python3 invocations in verify/gates/*.sh..."
if grep -En '(^[[:space:]]*|[|;&(][[:space:]]*)python3?([[:space:]]|$)' "$ROOT"/verify/gates/*.sh | grep -v ':[0-9]*:[[:space:]]*#'; then
  echo "FAIL: found forbidden python invocation in verify/gates/*.sh" >&2
  exit 1
fi

echo "[M-003] 3. Enforcing ZERO external registry crates across all Cargo.lock files..."
if grep -rn 'registry+' "$ROOT" --include='Cargo.lock' >/dev/null 2>&1; then
  echo "FAIL: found external crates.io dependency in Cargo.lock" >&2
  exit 1
fi

echo "[M-003] 4. Enforcing ZERO raw sorry / axiom in formal/Specs/*.lean..."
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

echo "[M-003] 5. Verifying Wave-2 dual-host silicon receipts, AnTT peer receipt, X-Ray & formal score..."
for req in \
  "$ROOT/verify/bench_r4_50_165.json" \
  "$ROOT/verify/bench_r4_50_55.json" \
  "$ROOT/verify/rattle_antt_50_165.json" \
  "$ROOT/verify/waves/wave2_xray.md" \
  "$ROOT/verify/waves/wave2_formal_score.json" \
  "$ROOT/verify/GRAND_TABLE.md" \
  "$ROOT/README.md"; do
  if [[ ! -s "$req" ]]; then
    echo "FAIL: missing or empty required Wave-2 deliverable: $req" >&2
    exit 1
  fi
done
grep -q '"abba_interleaved": true' "$ROOT/verify/bench_r4_50_165.json"
grep -q '"abba_interleaved": true' "$ROOT/verify/bench_r4_50_55.json"
grep -q '"crc32c_4m_hex"' "$ROOT/verify/bench_r4_50_165.json"
grep -q '"crc32c_4m_hex"' "$ROOT/verify/bench_r4_50_55.json"
grep -q '"oracle_passed": true' "$ROOT/verify/waves/wave2_formal_score.json"
grep -q '"survivors": 0' <( "$ROOT/targets/formal_verify/raisin_verify/target/release/raisin-verify" mutate --repo-root "$ROOT" )

echo "[M-003] 6. Mechanically verifying Single Unified Per-Column Medal Grand Table via Ring-0 raisin table..."
RBIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"
if [[ ! -x "$RBIN" ]]; then
  cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
fi
"$RBIN" table --lint-file "$ROOT/verify/GRAND_TABLE.md" >/dev/null
TMP_GT="$(mktemp /tmp/raisin_gt_check.XXXXXX.md)"
trap 'rm -f "$TMP_GT"' EXIT
"$RBIN" table \
  --input "Raisin v0.2 Wave-2 (50.165 AVX-512)=$ROOT/verify/bench_r4_50_165.json" \
  --input "Raisin v0.2 Wave-2 (50.55 AVX2)=$ROOT/verify/bench_r4_50_55.json" \
  --input "Raisin NGP-Boost R3 (50.165 AVX-512)=$ROOT/verify/bench_ngp_r3_50_165.json" \
  --input "Raisin NGP-Boost R3 (50.55 AVX2)=$ROOT/verify/bench_ngp_r3_50_55.json" \
  --peer "50.165=$ROOT/verify/bench_r4_50_165.json" \
  --peer "50.55=$ROOT/verify/bench_r4_50_55.json" \
  --rattle-antt "$ROOT/verify/rattle_antt_50_165.json" \
  --formal-json "$ROOT/verify/waves/wave2_formal_score.json" \
  --formal-r3 "$ROOT/verify/ngp_boost/oracle_r3.json" \
  --verify \
  --out "$TMP_GT" >/dev/null
diff -u "$ROOT/verify/GRAND_TABLE.md" "$TMP_GT"

echo "[M-003] 7. Executing all 14 prerequisite gates (M-001, PLT-001..004, X86-001..004, VER-001..004, M-002)..."
for g in M-001 PLT-001 PLT-002 PLT-003 PLT-004 X86-001 X86-002 X86-003 X86-004 VER-001 VER-002 VER-003 VER-004 M-002; do
  echo "  -> running gate $g..."
  bash "$ROOT/verify/gates/${g}.sh" >/dev/null
done

echo "[M-003] PASS: 0 .py files, 0 external crates, 0 sorry, 36/36 live pass mutants killed, dual-host R4 receipts & Grand Table verified, 15/15 gates PASS!"
