#!/bin/sh
# Each run uses a fresh build directory and the verified cache pinned by SOURCE.sha256.
set -eu
run=$(CDPATH= cd "$(dirname "$0")" && pwd)
cd "$run"
shasum -a 256 -c SOURCE.sha256
(cd ../control-storage.YYtnzr && shasum -a 256 -c CACHE.sha256 > /dev/null)
base=$(cd ../.. && pwd)
packages="$base/.runs/lean-audit-v4.4ZceTa/mathlib-project/.lake/packages"
export MATHLIB_PACKAGES="$packages"
rev=$(git -C "$packages/mathlib" rev-parse HEAD)
test "$rev" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
build=$(mktemp -d "$run/replay.XXXXXX")
cd "$build"
printf 'Build directory %s\n' "$build"
sh "$run/env.sh" lean --version > version.log
grep -F 'version 4.36.0' version.log
printf 'Mathlib %s\n' "$rev" >> version.log
cp "$run/kernel.json" .
for mod in ZeroCounts AuxiliaryCount BoundaryLogs LevinsonReduction; do
  cp "$run/$mod.lean" .
  if grep -nE '(^|[^[:alnum:]_])(native_decide|sorry|admit|axiom)([^[:alnum:]_]|$)' "$mod.lean"; then exit 1; fi
  sh "$run/env.sh" lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1
  printf '%s\n' "$mod" >> built.log
done
decls=$(sed -n 's/^#print axioms //p' LevinsonReduction.lean)
test -n "$decls"
for required in Levinson.dyadic_levinson Levinson.levinson_littlewood Levinson.proportion_gt_one_third_of_block_moments; do
  grep -Fx "#print axioms $required" LevinsonReduction.lean > /dev/null
done
for decl in $decls; do
  grep -Fx "'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" LevinsonReduction.log
done
sh "$run/env.sh" leanexport LevinsonReduction -- $decls > proofs.ndjson
sh "$run/env.sh" nanoda_bin kernel.json > nanoda.log 2>&1
grep -E '^Checked [0-9]+ declarations with no errors$' nanoda.log
shasum -a 256 proofs.ndjson kernel.json ZeroCounts.log AuxiliaryCount.log BoundaryLogs.log LevinsonReduction.log nanoda.log built.log version.log > RECEIPT.sha256
shasum -a 256 -c RECEIPT.sha256
if test -f "$run/RECEIPT.sha256"; then
  cmp "$run/RECEIPT.sha256" RECEIPT.sha256
  printf '%s\n' 'Replay matches the original receipt.'
fi
