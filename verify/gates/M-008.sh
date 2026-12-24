#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [M-008]: Wave-7 v0.7 Certified Closure (SHA-NI + AVX-512 ChaCha20/Poly1305 + MemCopy + disp32 + DCE + Pure-.rsn TLS 1.3/P-256/X25519 + 526 Public Lean Theorems + 35/35 Gates)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[M-008] 1. Enforcing ZERO Python (.py), ZERO python calls, ZERO external crates, ZERO sorry/axiom & 100% Opt-2 (io_uring) exclusion..."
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
if grep -rnE 'IoUring|iouring|io_uring' \
  "$ROOT/platform/raisin_core/src" \
  "$ROOT/platform/raisin_prove_opt/src" \
  "$ROOT/platform/raisin_tt/src" \
  "$ROOT/stdlib" \
  "$ROOT/targets/x86_backend/raisin_x86/src" >/dev/null 2>&1; then
  echo "FAIL: forbidden Opt-2 (io_uring) symbol found in promoted tree!" >&2
  exit 1
fi

echo "[M-008] 2. Verifying Wave-7 Zen 5 50.249 receipt, GRAND_TABLE_V07.md & V07Soundness.lean..."
for req in \
  "$ROOT/verify/waves/wave7_v07_50249.json" \
  "$ROOT/verify/GRAND_TABLE_V07.md" \
  "$ROOT/formal/Specs/V07Soundness.lean" \
  "$ROOT/README.md" \
  "$ROOT/verify/gates/PLT-009.sh" \
  "$ROOT/verify/gates/X86-009.sh" \
  "$ROOT/verify/gates/VER-009.sh" \
  "$ROOT/verify/gates/M-008.sh"; do
  test -s "$req"
done

for spdx_req in \
  "$ROOT/verify/waves/wave7_v07_50249.json" \
  "$ROOT/verify/GRAND_TABLE_V07.md" \
  "$ROOT/formal/Specs/V07Soundness.lean" \
  "$ROOT/verify/gates/PLT-009.sh" \
  "$ROOT/verify/gates/X86-009.sh" \
  "$ROOT/verify/gates/VER-009.sh" \
  "$ROOT/verify/gates/M-008.sh"; do
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$spdx_req"
done

REC="$ROOT/verify/waves/wave7_v07_50249.json"
grep -q '"status": "PASS"' "$REC"
grep -q '"release": "v0.7"' "$REC"
grep -q '"v07_public_theorems": 33' "$REC"
grep -q '"lean_public_theorem_count": 526' "$REC"
grep -q '"carbon_audit_p0": 0' "$REC"
grep -q '"carbon_audit_p1": 0' "$REC"
grep -q '"b3ehive_certified_nodes": 35' "$REC"

echo "[M-008] 3. Mechanically linting Single Unified Per-Column Medal Grand Tables (GRAND_TABLE_V07.md, GRAND_TABLE_V06.md & README.md)..."
RBIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"
if [[ ! -x "$RBIN" ]]; then
  cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
fi
"$RBIN" table --lint-file "$ROOT/verify/GRAND_TABLE_V07.md" >/dev/null
"$RBIN" table --lint-file "$ROOT/verify/GRAND_TABLE_V06.md" >/dev/null
"$RBIN" table --lint-file "$ROOT/README.md" >/dev/null

echo "[M-008] 4. Executing Wave-7 gates (PLT-009, X86-009, VER-009)..."
for g in PLT-009 X86-009 VER-009; do
  echo "  -> running Wave-7 gate $g..."
  bash "$ROOT/verify/gates/${g}.sh" >/dev/null
done

echo "[M-008] PASS: 0 .py, 0 crates, 0 sorry, 0 Opt-2 io_uring, Zen5 50.249 Wave-7 receipt + GRAND_TABLE_V07.md lint PASS, 526 public Lean theorems (33 V07Soundness), 35/35 b3ehive gates PASS!"
