#!/bin/sh
set -eu

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd -P)
cd "$ROOT"

if ! command -v nanoda_bin >/dev/null 2>&1; then
  echo 'nanoda_bin is required. See the pinned installation command in README.md.' >&2
  exit 1
fi

python3 -u scripts/verify_all.py newman
lake build lean4export/lean4export

OUT=$(mktemp -d "$ROOT/.lake/newman-kernel.XXXXXX")
echo "Independent kernel artifacts: $OUT"
BASE_LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$ROOT/.lake/verify_build/newman:$BASE_LEAN_PATH"

python3 - "$OUT" <<'PY'
import json
import re
import subprocess
import sys
from pathlib import Path

out = Path(sys.argv[1])
source = Path("lean/newman-conjecture")
roots = re.findall(r"^#print axioms (\S+)$", (source / "Audit.lean").read_text(), re.M)
if not roots or len(set(roots)) != len(roots):
    raise SystemExit("Expected a nonempty list of distinct Newman audit declarations")
exporter = Path(".lake/packages/lean4export/.lake/build/bin/lean4export").resolve()
(out / "roots.txt").write_text("\n".join(roots) + "\n")
with (out / "proofs.ndjson").open("wb") as proof, (out / "export.log").open("wb") as log:
    subprocess.run([str(exporter), "Audit", "--", *roots], stdout=proof, stderr=log, check=True)
config = json.loads((source / "kernel.json").read_text())
config.update(export_file_path="proofs.ndjson", num_threads=1)
(out / "kernel.json").write_text(json.dumps(config, indent=2) + "\n")
PY

cd "$OUT"
if ! nanoda_bin kernel.json > kernel.log 2>&1; then
  cat kernel.log
  exit 1
fi
cat kernel.log
grep -Eq '^Checked [1-9][0-9]* declarations with no errors$' kernel.log
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum proofs.ndjson kernel.json roots.txt > SHA256SUMS
else
  shasum -a 256 proofs.ndjson kernel.json roots.txt > SHA256SUMS
fi
