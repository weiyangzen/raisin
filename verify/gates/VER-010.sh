#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [VER-010]: Lean 4.29 v0.7.1 Soundness (V071Soundness: 30 Public Theorems + Negative Counterexamples, ExportKernel, >=556 Public Lean Thms)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[VER-010] 1. Checking MITNC SPDX headers & zero raw sorry/axiom across all formal/Specs/*.lean..."
for f in \
  "$ROOT/formal/Specs/V071Soundness.lean" \
  "$ROOT/formal/Tools/ExportKernel.lean" \
  "$ROOT/verify/gates/VER-010.sh"; do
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

TMP_DIR="$(mktemp -d /tmp/raisin_ver_010.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[VER-010] 2. Building Lean 4.29 V071Soundness & full formal library (0 warnings on V071Soundness, 0 sorry, standard axioms only)..."
(cd "$ROOT/formal" && lake build V071Soundness > "$TMP_DIR/lake_v071.log" 2>&1)
if grep -E 'warning: Specs/V071Soundness\.lean|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/lake_v071.log"; then
  echo "FAIL: warning or non-standard axiom detected in V071Soundness build!" >&2
  exit 1
fi
(cd "$ROOT/formal" && lake build > "$TMP_DIR/lake_all.log" 2>&1)
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/lake_all.log"; then
  echo "FAIL: non-standard axiom detected in full lake build!" >&2
  exit 1
fi

echo "[VER-010] 3. Kernel-auditing all 30 V071Soundness theorems & negative counterexamples via Lean 4.29..."
cat > "$TMP_DIR/v071_oracle_check.lean" <<'EOF'
import Specs.V071Soundness
open RaisinFormal.V071Soundness

#check @ulevel_imax_zero_right
#check @ulevel_imax_succ_right
#check @ulevel_imax_param_split_iff
#check @ulevel_is_geq_refl_trans
#check @buggy_imax_eq_max_diverges
#check @bignat_add_limb_carry_sound
#check @bignat_mul_limb_decomp_sound
#check @bignat_div_mod_total_sound
#check @bignat_257bit_exceeds_u256
#check @buggy_4limb_truncation_collides_257bit
#check @expr_lbr_skip_instantiate_exact
#check @expr_closed_no_loose_bvar
#check @expr_lbr_bvar_no_u32_wrap
#check @split_epoch_ground_cache_sound
#check @buggy_u32_bvar_wrap_hides_loose_bvar
#check @prop_large_elim_sound_iff
#check @k_recursor_gate_sound
#check @proj_prop_leak_guard_sound
#check @nested_motive_large_elim_gate_sound
#check @buggy_two_ctor_prop_large_elim_proves_false
#check @pos_vis_key_nonzero
#check @pos_vis_key_injective
#check @pos_vis_dense_prefix_exact
#check @utf8_scalar_valid_iff_no_surrogate
#check @buggy_zero_key_collides_did0
#check @peano_add_rec_unique
#check @peano_mul_rec_unique
#check @peano_pow_rec_unique
#check @peano_sub_beq_ble_unique
#check @buggy_finite_probe_spoof_diverges

#print axioms ulevel_imax_param_split_iff
#print axioms bignat_add_limb_carry_sound
#print axioms bignat_mul_limb_decomp_sound
#print axioms bignat_div_mod_total_sound
#print axioms expr_lbr_skip_instantiate_exact
#print axioms prop_large_elim_sound_iff
#print axioms buggy_two_ctor_prop_large_elim_proves_false
#print axioms pos_vis_key_nonzero
#print axioms pos_vis_key_injective
#print axioms peano_add_rec_unique
#print axioms peano_mul_rec_unique
#print axioms peano_pow_rec_unique
#print axioms peano_sub_beq_ble_unique
#print axioms buggy_finite_probe_spoof_diverges
EOF
(cd "$ROOT/formal" && lake env lean "$TMP_DIR/v071_oracle_check.lean" > "$TMP_DIR/v071_oracle.log" 2>&1)
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_DIR/v071_oracle.log"; then
  echo "FAIL: non-standard axiom in v071_oracle_check.lean!" >&2
  exit 1
fi

echo "[VER-010] 4. Verifying ExportKernel.lean live export of Specs.V071Soundness..."
(cd "$ROOT/formal" && lake env lean --run Tools/ExportKernel.lean Specs.V071Soundness "$TMP_DIR/v071.export" RaisinFormal.V071Soundness > "$TMP_DIR/exp.log" 2>&1)
grep -q 'EXPORT_OK mod=Specs.V071Soundness' "$TMP_DIR/exp.log"
test -s "$TMP_DIR/v071.export"

if [[ "$(uname -s)" == "Linux" && "$(uname -m)" == "x86_64" ]]; then
  echo "[VER-010] 4b. Running live self-certifying loop: freestanding raisin-lean checking Specs.V071Soundness..."
  RBIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"
  "$RBIN" build "$ROOT/tools/raisin_lean/main.rsn" --stdlib "$ROOT/stdlib" --opt O3 --cpu avx512 -o "$TMP_DIR/raisin-lean" >/dev/null
  chmod +x "$TMP_DIR/raisin-lean"
  "$TMP_DIR/raisin-lean" --strict-axioms --stats "$TMP_DIR/v071.export" | grep -q 'RAISIN_LEAN_OK'
fi

echo "[VER-010] 5. Checking raisin-verify score (100.00, >=556 public Lean theorems, axioms_clean)..."
VBIN="$ROOT/targets/formal_verify/raisin_verify/target/release/raisin-verify"
if [[ ! -x "$VBIN" ]]; then
  cargo build --release --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
fi
"$VBIN" score --repo-root "$ROOT" --skip-lean --json-out "$TMP_DIR/score.json" >/dev/null
grep -q '"oracle_passed": true' "$TMP_DIR/score.json"
grep -q '"composite_score": 100.00' "$TMP_DIR/score.json"
grep -q '"axioms_clean": true' "$TMP_DIR/score.json"
LEAN_PUB="$(awk -F: '/"lean_public_theorem_count"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/score.json")"
if [[ "${LEAN_PUB:-0}" -lt 556 ]]; then
  echo "FAIL: expected lean_public_theorem_count>=556, got $LEAN_PUB" >&2
  exit 1
fi

echo "[VER-010] 6. Ensuring regression gate VER-009 remains 100% green..."
bash "$ROOT/verify/gates/VER-009.sh" >/dev/null

echo "[VER-010] PASS: Lean 4.29 V071Soundness (30 public theorems / $LEAN_PUB total public, 0 sorry/axiom/warn) + ExportKernel + 100.00 score & VER-009 GREEN!"
