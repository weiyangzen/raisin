#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [VER-009]: Lean 4.29 v0.7 Soundness (V07Soundness: 33 Public Theorems + Negative Counterexamples, >=526 Public Lean Thms)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[VER-009] 1. Checking MITNC SPDX headers, zero sorry/axiom, zero Python & zero external crates..."
for f in \
  "$ROOT/formal/Specs/V07Soundness.lean" \
  "$ROOT/verify/gates/VER-009.sh"; do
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

TMP_DIR="$(mktemp -d /tmp/raisin_ver_009.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[VER-009] 2. Building Lean 4.29 V07Soundness & full formal library (0 warnings on V07Soundness, 0 sorry, standard axioms only)..."
(cd "$ROOT/formal" && lake build V07Soundness > "$TMP_DIR/lake_v07.log" 2>&1)
if grep -E 'warning: Specs/V07Soundness\.lean|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/lake_v07.log"; then
  echo "FAIL: warning or non-standard axiom detected in V07Soundness build!" >&2
  exit 1
fi
(cd "$ROOT/formal" && lake build > "$TMP_DIR/lake_all.log" 2>&1)
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/lake_all.log"; then
  echo "FAIL: non-standard axiom detected in full lake build!" >&2
  exit 1
fi

echo "[VER-009] 3. Kernel-auditing all 33 V07Soundness theorems & negative counterexamples via Lean 4.29..."
cat > "$TMP_DIR/v07_oracle_check.lean" <<'EOF'
import Specs.V07Soundness
open RaisinFormal.V07Soundness

#check @be_u16_roundtrip
#check @be_u32_roundtrip
#check @be_u64_roundtrip
#check @be_u64_eq_bswap_le
#check @mul_hi_u64_exact_decomp
#check @mul_hi_u64_comm
#check @mul_hi_u64_bound
#check @buggy_le_instead_of_be_diverges
#check @buggy_trunc_mul_loses_high_bits
#check @memcopy_load_before_store_matches_snapshot
#check @memcopy_preserves_outside_range
#check @arena_two_tier_destroy_sound
#check @buggy_naive_forward_copy_corrupts_overlap
#check @sha256_ch_maj_exact
#check @sha256_sigma_hw_rot_exact
#check @chacha20_qr_two_addr_eq_ref
#check @chacha20_xor_inplace_involution
#check @poly1305_carry_fold_mod_p1305
#check @poly1305_radix26_recompose_exact
#check @buggy_poly1305_dropped_carry_diverges
#check @buggy_chacha_qr_wrong_rot_diverges
#check @p256_fp_mont_pinv_exact
#check @p256_fn_n2_zero_mul_exact
#check @p256_fn_n3_zero_mul_exact
#check @p256_inv_free_verify_iff
#check @p256_rn_257bit_no_wrap_sound
#check @buggy_verify_skip_z_nonzero_accepts_infinity
#check @buggy_verify_mod256_wrap_rn_false_positive
#check @backward_dce_dead_phi_cycle_sound
#check @disp32_static_proven_nonneg_exact
#check @dir_scan_state_pack_unpack_exact
#check @buggy_dce_dropping_effectful_store_diverges
#check @buggy_disp32_signed_overflow_wraps_negative

#print axioms be_u64_eq_bswap_le
#print axioms mul_hi_u64_exact_decomp
#print axioms memcopy_load_before_store_matches_snapshot
#print axioms poly1305_carry_fold_mod_p1305
#print axioms p256_fn_n2_zero_mul_exact
#print axioms p256_fn_n3_zero_mul_exact
#print axioms p256_inv_free_verify_iff
#print axioms p256_rn_257bit_no_wrap_sound
#print axioms backward_dce_dead_phi_cycle_sound
#print axioms disp32_static_proven_nonneg_exact
#print axioms dir_scan_state_pack_unpack_exact
EOF
(cd "$ROOT/formal" && lake env lean "$TMP_DIR/v07_oracle_check.lean" > "$TMP_DIR/v07_oracle.log" 2>&1)
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/v07_oracle.log"; then
  echo "FAIL: non-standard axiom in v07_oracle_check.lean!" >&2
  exit 1
fi

echo "[VER-009] 4. Checking raisin-verify score (100.00, >=526 public Lean theorems, axioms_clean)..."
VBIN="$ROOT/targets/formal_verify/raisin_verify/target/release/raisin-verify"
if [[ ! -x "$VBIN" ]]; then
  cargo build --release --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
fi
"$VBIN" score --repo-root "$ROOT" --skip-lean --json-out "$TMP_DIR/score.json" >/dev/null
grep -q '"oracle_passed": true' "$TMP_DIR/score.json"
grep -q '"composite_score": 100.00' "$TMP_DIR/score.json"
grep -q '"axioms_clean": true' "$TMP_DIR/score.json"
LEAN_PUB="$(awk -F: '/"lean_public_theorem_count"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/score.json")"
if [[ "${LEAN_PUB:-0}" -lt 526 ]]; then
  echo "FAIL: expected lean_public_theorem_count>=526, got $LEAN_PUB" >&2
  exit 1
fi

echo "[VER-009] PASS: Lean 4.29 V07Soundness (33 public theorems / $LEAN_PUB total public, 0 sorry/axiom/warn) + 100.00 composite score!"
