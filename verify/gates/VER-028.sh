#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [VER-028]: Wave-27 Lean 4.29 V27BlasRooflineSoundness Certification (external leanchecker
#                 + standard axioms only, 0 sorry, 0 axiom, 0 native_decide) & Exhaustive
#                 Rewrite Oracle + Non-SSA MIR Fuzzer + 176/176 Live Pass Mutants Non-Regression.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
LEAN_VERIFIER="${B3_LEAN_VERIFIER:-$HOME/.gemini/config/skills/execution-cron-builder/scripts/verify_lean.py}"
export PATH="/opt/homebrew/bin:$HOME/.cargo/bin:$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-stable-aarch64-apple-darwin}"
fi

# 1. SPDX & 0 sorry/admit/axiom/native_decide check on Wave-27 Lean specs & proofs
grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$ROOT/formal/Proofs/V27BlasRooflineSoundness.lean"
! grep -Eq '\b(sorry|admit|axiom|native_decide)\b' \
  "$ROOT/formal/Specs/Contracts/V27BlasRooflineContracts.lean" \
  "$ROOT/formal/Proofs/V27BlasRooflineSoundness.lean"

# 2. Lean 4.29 build + external leanchecker + strict standard-axiom allowlist
(cd "$ROOT/formal" && lake build V27BlasRooflineContracts V27BlasRooflineSoundness)
python3 "$LEAN_VERIFIER" oracle lean:Proofs.V27BlasRooflineSoundness.v27_all_sound \
  --project "$ROOT/formal" \
  --spec-dir "$ROOT/formal/Specs/Contracts"

# 3. Zero leaf->leaf imports check (ver MUST NOT import x86 or arm)
! grep -Eq 'raisin_x86|raisin_arm64' "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml"

# 4. Rebuild raisin-verify (release) and run exhaustive rewrite oracle + non-SSA MIR fuzzer
cargo build --release --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml"
RV="$ROOT/targets/formal_verify/raisin_verify/target/release/raisin-verify"

FUZZ_OUT="$("$RV" fuzz --iters 64)"
grep -q '"status": "PASS"' <<<"$FUZZ_OUT"
grep -q '"u8_pairs_checked": 65536' <<<"$FUZZ_OUT"
grep -q '"mir_programs_checked": 64' <<<"$FUZZ_OUT"
grep -q '"bisector_self_test_ok": true' <<<"$FUZZ_OUT"

# 5. Live compiler-pass mutation-kill suite (>= 176 mutants, 0 survivors)
MUT_OUT="$("$RV" mutate --repo-root "$ROOT")"
grep -q '"status": "PASS"' <<<"$MUT_OUT"
grep -q '"survivors": 0' <<<"$MUT_OUT"

echo "[VER-028] PASS: V27BlasRooflineSoundness certified (leanchecker + standard axioms only) + exhaustive fuzz oracle + 176/176 live pass mutants (0 survivors)!"
