#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
root=$(cd "$src/../.." && pwd)
out=$(mktemp -d "$root/.runs/mr2016-stage2-replay.XXXXXX")
echo "$out"
while IFS= read -r module; do cp "$src/$module.lean" "$out/"; done < "$src/modules.txt"
cp "$src/modules.txt" "$src/roots.txt" "$src/kernel.json" "$out/"
cd "$out"
exec sh "$src/../control-storage.YYtnzr/cache-env.sh" track-a sh -eu -c '
export LEAN_PATH="$PWD:$LEAN_PATH"
lean --version > lean-version.txt
while IFS= read -r module; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean" > "$module.log" 2>&1
done < modules.txt
xargs leanexport Audit -- < roots.txt > proofs.ndjson
nanoda_bin kernel.json > kernel.log 2>&1
cat Audit.log kernel.log
'
