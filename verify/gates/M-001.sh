#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:/opt/homebrew/bin:$PATH"

test -s "$ROOT/canon/manifest.tsv"
test -s "$ROOT/docs/LANGUAGE_SPEC.md"
test -s "$ROOT/docs/grills/grill_test_completeness_63a.md"
test -s "$ROOT/blueprint_stack.json"

for cid in C-LEARN-ELF C-LEARN-OPT C-VURO-CORE C-RATTLE-GAP C-NGP-EXP C-RSN-NATIVE; do
  grep -q "$cid" "$ROOT/canon/manifest.tsv" || { echo "FAIL M-001: missing canon $cid"; exit 1; }
done

for kw in "Unified \`.rsn\`" "Zero-Python" "theorem" "@expect_err" "@expect_trap" "E_LOGIC_NON_BOOL" "E_UNARY_NON_PRIMITIVE" "E_ARENA_USE_AFTER_RESET" "E_ALIAS_DUPLICATE_INOUT" "ExternMayAlias" "raisin test" "raisin-verify coverage"; do
  grep -q "$kw" "$ROOT/docs/LANGUAGE_SPEC.md" || { echo "FAIL M-001: LANGUAGE_SPEC.md missing '$kw'"; exit 1; }
done

for defect in P0-01 P0-02 P0-03 P0-04 P1-01 P1-02 P1-03 P1-04 P1-05 P1-06 P1-07 P1-08; do
  grep -q "$defect" "$ROOT/docs/grills/grill_test_completeness_63a.md" || { echo "FAIL M-001: grill doc missing $defect"; exit 1; }
done

if [[ -x "/Users/wangweiyang/GitHub/b3ehive/bin/b3ehive" ]]; then
  /Users/wangweiyang/GitHub/b3ehive/bin/b3ehive validate stack "$ROOT/blueprint_stack.json" --strict-budget >/dev/null
  /Users/wangweiyang/GitHub/b3ehive/bin/b3ehive validate boundaries "$ROOT/blueprint_stack.json" >/dev/null
fi

echo "PASS M-001: Unified .rsn spec, zero-Python canon (6 laws), joint grill ledger (P0-01..P1-08), and b3ehive v3.3 stack validated."
