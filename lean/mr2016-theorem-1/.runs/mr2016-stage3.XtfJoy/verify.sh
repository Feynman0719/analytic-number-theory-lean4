#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
out=$(mktemp -d "$src/../mr2016-stage3-replay.XXXXXX")
printf '%s\n' "$out"
(cd "$src" && shasum -a 256 -c SOURCE.sha256 && shasum -a 256 -c DEPENDENCIES.sha256) > "$out/input-hashes.log"
(cd "$src/../control-storage.YYtnzr" && shasum -a 256 -c CACHE.sha256) > "$out/control-hashes.log"
(cd "$src/../mr2016-stage2.9SlUDb" && shasum -a 256 -c SOURCE.sha256) > "$out/stage2-hashes.log"
packages=${MATHLIB_PACKAGES:-"$src/../lean-audit-v4.4ZceTa/mathlib-project/.lake/packages"}
cp "$src"/modules.txt "$src"/roots.txt "$src"/kernel.json "$src"/env.sh "$out"/
while IFS= read -r m; do cp "$src/$m.lean" "$out/"; done < "$src/modules.txt"
cd "$out"
sh ./env.sh lean --version > lean-version.txt
git -C "$packages/mathlib" rev-parse HEAD >> lean-version.txt
cmp "$src/lean-version.txt" lean-version.txt
while IFS= read -r m; do
  sh ./env.sh lean -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.log" 2>&1
done < modules.txt
sh ./env.sh sh -ec 'xargs leanexport MR3Audit -- < roots.txt > proofs.ndjson && nanoda_bin kernel.json > kernel.log 2>&1'
python3 - <<'PY'
import json
from pathlib import Path
roots = Path("roots.txt").read_text().splitlines()
log = Path("MR3Audit.log").read_text()
permitted = set(json.loads(Path("kernel.json").read_text())["permitted_axioms"])
for root in roots:
    lines = [line for line in log.splitlines() if line.startswith(f"'{root}' depends on axioms: [")]
    if len(lines) != 1 or set(lines[0].split("[", 1)[1].removesuffix("]").split(", ")) - permitted:
        raise SystemExit(f"Unexpected or missing axiom report for {root}")
print(f"Audited {len(roots)} root declarations")
PY
cat kernel.log
