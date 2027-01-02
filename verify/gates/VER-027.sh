#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [VER-027]: Wave-26 v1.5-occam Exhaustive Rewrite Oracle, Non-SSA Random MIR Fuzzer,
#                 176 Live Pass Mutants (MUT-171..176, 0 Survivors) & Lean 4.29 V26OccamSoundness.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
LEAN_VERIFIER="${B3_LEAN_VERIFIER:-$HOME/.gemini/config/skills/execution-cron-builder/scripts/verify_lean.py}"
export PATH="/opt/homebrew/bin:$HOME/.cargo/bin:$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-stable-aarch64-apple-darwin}"
fi

# 1. SPDX & 0 sorry/admit/axiom/native_decide check on V26OccamSoundness.lean
grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$ROOT/formal/Proofs/V26OccamSoundness.lean"
! grep -Eq '\b(sorry|admit|axiom|native_decide)\b' "$ROOT/formal/Proofs/V26OccamSoundness.lean"

# 2. Lean 4.29 build + external leanchecker + strict standard-axiom allowlist
(cd "$ROOT/formal" && lake build V26OccamContracts V26OccamSoundness)
python3 "$LEAN_VERIFIER" oracle lean:Proofs.V26OccamSoundness.v26_all_sound \
  --project "$ROOT/formal" \
  --spec-dir "$ROOT/formal/Specs/Contracts"

# 3. Zero leaf->leaf imports check (ver MUST NOT import x86 or arm)
! grep -Eq 'raisin_x86|raisin_arm64' "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml"

# 4. Build raisin-verify (release) and run exhaustive U8/I32/I64/F32/F64 rewrite oracle + non-SSA fuzzer
cargo test --release --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --lib v150_fuzz_oracle_exhaustive_and_non_ssa_pass_diff
cargo build --release --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml"
RV="$ROOT/targets/formal_verify/raisin_verify/target/release/raisin-verify"

FUZZ_OUT="$("$RV" fuzz --iters 64)"
grep -q '"status": "PASS"' <<<"$FUZZ_OUT"
grep -q '"u8_pairs_checked": 65536' <<<"$FUZZ_OUT"
grep -q '"i32_pairs_checked": 196' <<<"$FUZZ_OUT"
grep -q '"i64_pairs_checked": 196' <<<"$FUZZ_OUT"
grep -q '"f32_pairs_checked": 100' <<<"$FUZZ_OUT"
grep -q '"f64_pairs_checked": 100' <<<"$FUZZ_OUT"
grep -q '"mir_programs_checked": 64' <<<"$FUZZ_OUT"
grep -q '"bisector_self_test_ok": true' <<<"$FUZZ_OUT"

# 5. Live compiler-pass mutation-kill suite (>= 176 mutants incl. MUT-171..176, 0 survivors)
MUT_OUT="$("$RV" mutate --repo-root "$ROOT")"
grep -q '"status": "PASS"' <<<"$MUT_OUT"
grep -q '"survivors": 0' <<<"$MUT_OUT"
for mid in MUT-171 MUT-172 MUT-173 MUT-174 MUT-175 MUT-176; do
  grep -q "\"id\": \"$mid\"" <<<"$MUT_OUT"
done

echo "[VER-027] PASS: V26OccamSoundness certified (leanchecker) + exhaustive fuzz oracle (65536 U8 + 196 I32/I64 + 100 F32/F64 + 64 non-SSA MIR) + >=176 live pass mutants (0 survivors)!"
