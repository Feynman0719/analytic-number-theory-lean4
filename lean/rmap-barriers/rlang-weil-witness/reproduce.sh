#!/bin/sh
# Rebuild exactly three local modules and check the transitive proof export.
set -eu
run=$(CDPATH= cd "$(dirname "$0")" && pwd)
cd "$run"
shasum -a 256 -c SOURCE.sha256
shasum -a 256 -c B2_IMPORT.sha256
(cd ../rmap-b2a.vJedXG && shasum -a 256 -c SOURCE.sha256 && shasum -a 256 -c RECEIPT.sha256)
base=$(cd ../.. && pwd)
mathlib="$base/.runs/lean-audit-v4.4ZceTa/mathlib-project/.lake/packages/mathlib"
rev=$(git -C "$mathlib" rev-parse HEAD)
test "$rev" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
WEIL_BUILD=$(mktemp -d "$run/replay.XXXXXX")
export WEIL_BUILD
cd "$WEIL_BUILD"
printf 'Build directory %s\n' "$WEIL_BUILD"
script="$run/env.sh"
sh "$script" lean --version > version.log
grep -F 'version 4.36.0' version.log
printf 'Mathlib %s\n' "$rev" >> version.log
cp "$run/kernel.json" .
for mod in Criteria WeilTest B2WeilWitness; do
  cp "$run/$mod.lean" .
  if grep -nE '(^|[^[:alnum:]_])(native_decide|sorry|admit|axiom)([^[:alnum:]_]|$)' "$mod.lean"; then exit 1; fi
  sh "$script" lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1
  printf '%s\n' "$mod" >> built.log
done
for decl in B2_order G_autocorrelation test_values B2_quadratic B2_not_weilPositive continuous_beurling_weil_witness; do
  grep -Fx "'RLang.$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" B2WeilWitness.log
done
sh "$script" leanexport B2WeilWitness -- RLang.continuous_beurling_weil_witness RLang.B2_not_weilPositive RLang.B2_order RLang.test_values RLang.G_autocorrelation RLang.B2_quadratic RLang.LiPositive RLang.ClosureCriterion > proofs.ndjson
sh "$script" nanoda_bin kernel.json > nanoda.log 2>&1
grep -E '^Checked [0-9]+ declarations with no errors$' nanoda.log
shasum -a 256 proofs.ndjson kernel.json Criteria.log WeilTest.log B2WeilWitness.log nanoda.log built.log version.log > RECEIPT.sha256
shasum -a 256 -c RECEIPT.sha256
if test -f "$run/RECEIPT.sha256"; then
  cmp "$run/RECEIPT.sha256" RECEIPT.sha256
  printf '%s\n' 'Replay matches the original receipt.'
fi
