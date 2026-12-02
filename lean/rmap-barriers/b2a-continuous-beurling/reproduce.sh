#!/bin/sh
set -eu
run=$(CDPATH= cd "$(dirname "$0")" && pwd)
cd "$run"
shasum -a 256 -c SOURCE.sha256
base=$(cd ../.. && pwd)
mathlib="$base/.runs/lean-audit-v4.4ZceTa/mathlib-project/.lake/packages/mathlib"
rev=$(git -C "$mathlib" rev-parse HEAD)
test "$rev" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
RMAP_BUILD=$(mktemp -d "$run/replay.XXXXXX")
export RMAP_BUILD
cd "$RMAP_BUILD"
printf '%s\n' "$RMAP_BUILD"
script="$run/env.sh"
sh "$script" lean --version > version.log
printf 'Mathlib %s\n' "$rev" >> version.log
cp "$run/kernel.json" .
for mod in PrimeDensity Generated PrimePowers Band Euler Uniqueness Integers B2a Check; do
  cp "$run/$mod.lean" .
  sh "$script" lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1
  printf '%s\n' "$mod" >> built.log
done
sh "$script" leanexport Check -- B2.continuous_beurling_counterexample B2.p_cont B2.p_pos B2.powers_density B2.powers_eq B2.euler_terms B2.euler_eval B2.generated_lap B2.integers_eq B2.count_exact B2.count_mass B2.mellinWeight_eq B2.size_prime_atom B2.size_prime_finite > proofs.ndjson
sh "$script" nanoda_bin kernel.json > nanoda.log 2>&1
rg 'Checked [0-9]+ declarations with no errors' nanoda.log
shasum -a 256 proofs.ndjson kernel.json Check.log nanoda.log built.log version.log > RECEIPT.sha256
shasum -a 256 -c RECEIPT.sha256
