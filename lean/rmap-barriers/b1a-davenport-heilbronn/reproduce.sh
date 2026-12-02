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
cp "$run"/kernel.json .
for mod in DHModel Trig DHCompletion Identification BoxZero Tail Truncation Gaussian ExpCert LocalModel Rows FiniteCert Affine Square B1a Check; do
  cp "$run/$mod.lean" .
  sh "$script" lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1
  printf '%s\n' "$mod" >> built.log
done
sh "$script" leanexport Check -- RMap.plusFE RMap.minusFE RMap.entire RMap.slopes RMap.completedIdentification RMap.primitiveSeries RMap.boxZero RMap.split30 RMap.tailBudget RMap.rows_valid RMap.totals RMap.linear_model RMap.center_budget RMap.boundary_budget RMap.f2_zero > proofs.ndjson
sh "$script" nanoda_bin kernel.json > nanoda.log 2>&1
rg 'Checked [0-9]+ declarations with no errors' nanoda.log
shasum -a 256 proofs.ndjson kernel.json Check.log nanoda.log > RECEIPT.sha256
