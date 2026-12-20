#!/usr/bin/env bash
# Check the headline theorems: builds their modules, elaborates verify/Headline.lean,
# and fails unless every `#print axioms` lists only Lean's three standard axioms.
set -euo pipefail
cd "$(dirname "$0")/.."
mods=$(sed -n 's/^import //p' verify/Headline.lean)
lake build $mods
mkdir -p logs
out=$(lake env lean verify/Headline.lean 2>&1) || { echo "$out"; exit 1; }
echo "$out" | tee logs/headline_audit.log
flat=$(tr -s '\n ' '  ' <<<"$out")  # Lean wraps long axiom lists
n=$(grep -o "depends on axioms: \[propext, Classical.choice, Quot.sound\]" <<<"$flat" | wc -l)
want=$(grep -c "^#print axioms" verify/Headline.lean)
if [[ "$n" -eq "$want" ]] && ! grep -qiE "sorryAx|error" <<<"$out"; then
  echo "[PASS] $want headline theorems: statements match, standard axioms only."
else
  echo "[FAIL] unexpected axioms or errors above."; exit 1
fi
