#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
out=$(mktemp -d "$src/../mr2016-proof-replay.XXXXXX")
printf '%s\n' "$out"
(cd "$src" && shasum -a 256 -c SOURCE.sha256 && shasum -a 256 -c DEPENDENCIES.sha256) > "$out/input-hashes.log"
(cd "$src/../control-storage.YYtnzr" && shasum -a 256 -c CACHE.sha256) > "$out/control-hashes.log"
cp "$src"/modules.txt "$src"/roots.txt "$src"/kernel.json "$src"/theorem-kernel.json "$src"/check_statement.py "$src"/env.sh "$src"/build.sh "$out"/
while IFS= read -r m; do cp "$src/$m.lean" "$out/"; done < "$src/modules.txt"
cd "$out"
sh env.sh lean --version > lean-version.txt
git -C "${MATHLIB_PACKAGES:-$src/../lean-audit-v4.4ZceTa/mathlib-project/.lake/packages}/mathlib" rev-parse HEAD >> lean-version.txt
cmp "$src/lean-version.txt" lean-version.txt
python3 check_statement.py > statement.log
while IFS= read -r m; do sh build.sh "$m"; done < modules.txt
sh env.sh sh -ec 'xargs leanexport MR5Audit -- < roots.txt > proofs.ndjson && nanoda_bin kernel.json > kernel.log 2>&1'
python3 - <<'PY'
from pathlib import Path
import json, re
allowed = set(json.loads(Path('kernel.json').read_text())['permitted_axioms'])
output = Path('MR5Audit.log').read_text()
for n in Path('roots.txt').read_text().splitlines():
    ax = re.findall("^'" + re.escape(n) + r"' depends on axioms: \[([^\]]*)\]$", output, re.M)
    assert len(ax) == 1 and set(ax[0].split(', ')) == allowed, n
assert re.search(r'Checked \d+ declarations with no errors', Path('kernel.log').read_text())
PY
sh env.sh sh -ec 'leanexport TheoremOneAudit -- MR2016.theorem_1 > theorem-one.ndjson && nanoda_bin theorem-kernel.json > theorem-kernel.log 2>&1'
rg 'Checked [0-9]+ declarations with no errors' theorem-kernel.log
cmp "$src/TheoremOneAudit.log" TheoremOneAudit.log
cat kernel.log theorem-kernel.log
