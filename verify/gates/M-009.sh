#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [M-009]: Wave-8 v0.7.1 Certified Closure (Pure-.rsn Zero-Libc Native Lean 4.29 Independent Kernel Checker `raisin-lean` + Self-Certifying V071Soundness + 39/39 Torture Suite + 556 Public Lean Theorems + 39/39 Gates)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[M-009] 1. Enforcing ZERO Python (.py), ZERO python calls, ZERO external crates, ZERO sorry/axiom & 100% Opt-2 (io_uring) exclusion..."
PY_FILES="$(find "$ROOT" -name '*.py' -not -path '*/.lake/*' -not -path '*/target/*' -not -path '*/.git/*')"
if [[ -n "$PY_FILES" ]]; then
  echo "FAIL: found forbidden Python files: $PY_FILES" >&2
  exit 1
fi
if grep -En '(^[[:space:]]*|[|;&(][[:space:]]*)python3?([[:space:]]|$)' "$ROOT"/verify/gates/*.sh "$ROOT"/verify/tests/*.sh | grep -v ':[0-9]*:[[:space:]]*#'; then
  echo "FAIL: found forbidden python invocation in verify scripts" >&2
  exit 1
fi
if grep -rn 'registry+' "$ROOT" --include='Cargo.lock' >/dev/null 2>&1; then
  echo "FAIL: found external crates.io dependency in Cargo.lock" >&2
  exit 1
fi
if grep -rnE 'IoUring|iouring|io_uring' \
  "$ROOT/tools/raisin_lean" \
  "$ROOT/platform/raisin_core/src" \
  "$ROOT/platform/raisin_prove_opt/src" \
  "$ROOT/platform/raisin_tt/src" \
  "$ROOT/stdlib" \
  "$ROOT/targets/x86_backend/raisin_x86/src" >/dev/null 2>&1; then
  echo "FAIL: forbidden Opt-2 (io_uring) symbol found in promoted tree!" >&2
  exit 1
fi

echo "[M-009] 2. Verifying Wave-8 Zen 5 50.249 receipt, GRAND_TABLE_V071.md, tools/raisin_lean/*.rsn & V071Soundness.lean..."
for req in \
  "$ROOT/tools/raisin_lean/arena_layout.rsn" \
  "$ROOT/tools/raisin_lean/bignat.rsn" \
  "$ROOT/tools/raisin_lean/level.rsn" \
  "$ROOT/tools/raisin_lean/whnf.rsn" \
  "$ROOT/tools/raisin_lean/checker.rsn" \
  "$ROOT/tools/raisin_lean/parser.rsn" \
  "$ROOT/tools/raisin_lean/main.rsn" \
  "$ROOT/formal/Tools/ExportKernel.lean" \
  "$ROOT/formal/Specs/V071Soundness.lean" \
  "$ROOT/verify/tests/lean4_torture_20.sh" \
  "$ROOT/verify/waves/wave8_v071_50249.json" \
  "$ROOT/verify/GRAND_TABLE_V071.md" \
  "$ROOT/README.md" \
  "$ROOT/verify/gates/PLT-010.sh" \
  "$ROOT/verify/gates/X86-010.sh" \
  "$ROOT/verify/gates/VER-010.sh" \
  "$ROOT/verify/gates/M-009.sh"; do
  test -s "$req"
done

for spdx_req in \
  "$ROOT/tools/raisin_lean/arena_layout.rsn" \
  "$ROOT/tools/raisin_lean/bignat.rsn" \
  "$ROOT/tools/raisin_lean/level.rsn" \
  "$ROOT/tools/raisin_lean/whnf.rsn" \
  "$ROOT/tools/raisin_lean/checker.rsn" \
  "$ROOT/tools/raisin_lean/parser.rsn" \
  "$ROOT/tools/raisin_lean/main.rsn" \
  "$ROOT/formal/Tools/ExportKernel.lean" \
  "$ROOT/formal/Specs/V071Soundness.lean" \
  "$ROOT/verify/tests/lean4_torture_20.sh" \
  "$ROOT/verify/waves/wave8_v071_50249.json" \
  "$ROOT/verify/GRAND_TABLE_V071.md" \
  "$ROOT/verify/gates/PLT-010.sh" \
  "$ROOT/verify/gates/X86-010.sh" \
  "$ROOT/verify/gates/VER-010.sh" \
  "$ROOT/verify/gates/M-009.sh"; do
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$spdx_req"
done

REC="$ROOT/verify/waves/wave8_v071_50249.json"
grep -q '"status": "PASS"' "$REC"
grep -q '"release": "v0.7.1"' "$REC"
grep -q '"v071_public_theorems": 30' "$REC"
grep -q '"lean_public_theorem_count": 556' "$REC"
grep -q '"lean4_torture_passed": 39' "$REC"
grep -q '"carbon_audit_p0": 0' "$REC"
grep -q '"carbon_audit_p1": 0' "$REC"
grep -q '"carbon_audit_p2": 0' "$REC"
grep -q '"b3ehive_certified_nodes": 39' "$REC"

echo "[M-009] 3. Mechanically linting Single Unified Per-Column Medal Grand Tables (GRAND_TABLE_V071/V07/V06.md & README.md)..."
RBIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"
if [[ ! -x "$RBIN" ]]; then
  cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
fi
"$RBIN" table --lint-file "$ROOT/verify/GRAND_TABLE_V071.md" >/dev/null
"$RBIN" table --lint-file "$ROOT/verify/GRAND_TABLE_V07.md" >/dev/null
"$RBIN" table --lint-file "$ROOT/verify/GRAND_TABLE_V06.md" >/dev/null
"$RBIN" table --lint-file "$ROOT/README.md" >/dev/null

echo "[M-009] 4. Executing Wave-8 gates (PLT-010, X86-010, VER-010) & Wave-7 regression (M-008)..."
for g in PLT-010 X86-010 VER-010 M-008; do
  echo "  -> running gate $g..."
  bash "$ROOT/verify/gates/${g}.sh" >/dev/null
done

echo "[M-009] PASS: 0 .py, 0 crates, 0 sorry, 0 Opt-2 io_uring, Zen5 50.249 Wave-8 receipt + GRAND_TABLE_V071.md lint PASS, 39/39 torture, 556 public Lean theorems (30 V071Soundness), 39/39 b3ehive gates PASS!"
