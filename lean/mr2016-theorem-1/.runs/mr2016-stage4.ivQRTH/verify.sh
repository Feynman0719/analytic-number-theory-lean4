#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
out=$(mktemp -d "$src/../mr2016-stage4-replay.XXXXXX")
printf '%s\n' "$out"
(cd "$src" && shasum -a 256 -c SOURCE.sha256 && shasum -a 256 -c DEPENDENCIES.sha256) > "$out/input-hashes.log"
(cd "$src/../control-storage.YYtnzr" && shasum -a 256 -c CACHE.sha256) > "$out/control-hashes.log"
cp "$src"/modules.txt "$src"/roots.txt "$src"/kernel.json "$src"/kernel13.json "$src"/Audit13.lean "$src"/env.sh "$src"/build.sh "$out"/
while IFS= read -r m; do cp "$src/$m.lean" "$out/"; done < "$src/modules.txt"
cd "$out"
sh env.sh lean --version > lean-version.txt
git -C "${MATHLIB_PACKAGES:-$src/../lean-audit-v4.4ZceTa/mathlib-project/.lake/packages}/mathlib" rev-parse HEAD >> lean-version.txt
cmp "$src/lean-version.txt" lean-version.txt
while IFS= read -r m; do sh build.sh "$m"; done < modules.txt
sh env.sh sh -ec 'xargs leanexport MR4Audit -- < roots.txt > proofs.ndjson && nanoda_bin kernel.json > kernel.log 2>&1'
python3 - <<'PY'
from pathlib import Path
import json, re
expected = set(json.loads(Path('kernel.json').read_text())['permitted_axioms'])
log = Path('MR4Audit.log').read_text()
for name in Path('roots.txt').read_text().splitlines():
    ax = re.findall("^'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]$", log, re.M)
    assert len(ax) == 1 and set(ax[0].split(', ')) == expected, name
assert re.search(r'Checked \d+ declarations with no errors', Path('kernel.log').read_text())
PY
sh build.sh Audit13
sh env.sh sh -ec 'leanexport Audit13 -- MR2016.section_six_lemma_thirteen > lemma13.ndjson && nanoda_bin kernel13.json > kernel13.log 2>&1'
cat kernel.log kernel13.log
