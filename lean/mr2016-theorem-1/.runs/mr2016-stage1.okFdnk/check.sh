#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
root=$(cd "$src/../.." && pwd)
out=$(mktemp -d "$root/.runs/mr2016-replay.XXXXXX")
echo "$out"
cp "$src"/TargetDraft.lean "$src"/Ramare.lean "$src"/RamareMean.lean "$src"/Distance.lean "$src"/Audit.lean "$src"/kernel.json "$out/"
cd "$out"
exec sh "$src/../control-storage.YYtnzr/cache-env.sh" ingham sh -eu -c '
export LEAN_PATH="$PWD:$LEAN_PATH"
lean --version > lean-version.txt
lean -DwarningAsError=true TargetDraft.lean > target.log 2>&1
for module in Ramare Distance RamareMean Audit; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean" > "$module.log" 2>&1
done
leanexport Audit -- MR2016.ramare_window MR2016.correction_sum_eq MR2016.squareRemainder_eq_zero MR2016.norm_squareRemainder_le MR2016.ramare_square_mean MR2016.distance_block > proofs.ndjson
nanoda_bin kernel.json > kernel.log 2>&1
cat target.log Audit.log kernel.log
'
