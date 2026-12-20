#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.elan/bin:$PATH"

echo "[VER-001] 1/3 Checking zero raw sorry / axiom declarations in formal/Specs/*.lean..."
for lf in "$ROOT"/formal/Specs/*.lean; do
    base="$(basename "$lf")"
    case "$base" in
        _*) continue ;;
    esac
    # Strip Lean /- ... -/ block comments and -- line comments (zero Python!)
    CLEAN="$(awk '
        BEGIN { d = 0 }
        {
            line = $0; out = ""
            for (i = 1; i <= length(line); i++) {
                c2 = substr(line, i, 2)
                if (c2 == "/-") { d++; i++; continue }
                if (d > 0 && c2 == "-/") { d--; i++; continue }
                if (d == 0) {
                    if (c2 == "--") break
                    out = out substr(line, i, 1)
                }
            }
            print out
        }
    ' "$lf")"
    if grep -qE '(^|[^A-Za-z0-9_])sorry([^A-Za-z0-9_]|$)|^[[:space:]]*axiom[[:space:]]+' <<< "$CLEAN"; then
        echo "FAIL: forbidden sorry or axiom found in $lf" >&2
        exit 1
    fi
done

echo "[VER-001] 2/3 Running Lean 4.29 lake build across all formal/Specs modules..."
BUILD_OUT="$(cd "$ROOT/formal" && lake build 2>&1)"
if grep -qE 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' <<< "$BUILD_OUT"; then
    echo "FAIL: disallowed axiom detected in lake build output" >&2
    exit 1
fi

echo "[VER-001] 3/3 Kernel-checking VER-001 P0-01/P0-02/P0-03/P1-06/P1-09 theorems & axioms..."
TMP_LEAN="$ROOT/formal/Specs/_Ver001Audit.lean"
trap 'rm -f "$TMP_LEAN"' EXIT
cat > "$TMP_LEAN" <<'EOF'
import Specs.AntiCartesian
import Specs.StateMachines
import Specs.LeanEquivSuperset
import Specs.MirTV
import Specs.X86Refinement
import Specs.PipelineRefinement

#print axioms RaisinFormal.StateMachines.arena_returned_alias_reset_invalidates_origin
#print axioms RaisinFormal.StateMachines.arena_dup_inout_rejected_without_reset
#print axioms RaisinFormal.StateMachines.dbm_p1_06_canonical_precedence_witness
#print axioms RaisinFormal.X86Refinement.x86_p0_01_overlap_guarded_vec_exact_refinement
#print axioms RaisinFormal.X86Refinement.x86_p0_01_unguarded_vec_miscompiles_overlap
#print axioms RaisinFormal.PipelineRefinement.concrete_multiblock_loop_pipeline_soundness
EOF

AUD_OUT="$(cd "$ROOT/formal" && lake env lean "$TMP_LEAN" 2>&1)"
if grep -qE 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' <<< "$AUD_OUT"; then
    echo "FAIL: disallowed axiom in VER-001 audit:\n$AUD_OUT" >&2
    exit 1
fi
for thm in \
    arena_returned_alias_reset_invalidates_origin \
    arena_dup_inout_rejected_without_reset \
    dbm_p1_06_canonical_precedence_witness \
    x86_p0_01_overlap_guarded_vec_exact_refinement \
    x86_p0_01_unguarded_vec_miscompiles_overlap \
    concrete_multiblock_loop_pipeline_soundness; do
    if ! grep -q "$thm" <<< "$AUD_OUT"; then
        echo "FAIL: missing theorem audit for $thm" >&2
        exit 1
    fi
done

echo "[VER-001] PASS (all 6 core Lean 4.29 spec modules + P0-01/P0-02/P0-03/P1-06/P1-09 verified, 0 sorry, standard axioms only)"
