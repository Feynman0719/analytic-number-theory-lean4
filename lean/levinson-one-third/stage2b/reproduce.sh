#!/bin/sh
set -eu
run=$(CDPATH= cd "$(dirname "$0")" && pwd)
cd "$run"
shasum -a 256 -c SOURCE.sha256
(cd ../control-storage.YYtnzr && shasum -a 256 -c CACHE.sha256 > /dev/null)
stage1=$(cd ../levinson-stage1.BLDvlc && pwd)
(cd "$stage1" && shasum -a 256 -c SOURCE.sha256 > /dev/null)
stage2a=$(cd ../levinson-stage2a.tu8o1a && pwd)
(cd "$stage2a" && shasum -a 256 -c SOURCE.sha256 > /dev/null)
shasum -a 256 -c DEPENDENCIES.sha256 > /dev/null
packages=$(cd ../lean-audit-v4.4ZceTa/mathlib-project/.lake/packages && pwd)
export MATHLIB_PACKAGES="$packages"
rev=$(git -C "$packages/mathlib" rev-parse HEAD)
test "$rev" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
build=$(mktemp -d "$run/replay.XXXXXX")
cd "$build"
printf 'Build directory %s\n' "$build"
sh "$run/env.sh" lean --version > version.log
grep -F 'version 4.36.0' version.log
printf 'Mathlib %s\n' "$rev" >> version.log
for program in lean leanexport nanoda_bin; do
  binary=$(sh "$run/env.sh" sh -c 'command -v "$1"' sh "$program")
  shasum -a 256 "$binary" | awk -v name="$program" '{print $1 "  " name}' >> tool-hashes.log
done
cp "$run/kernel.json" .
mods='ReciprocalZeta DoubleResidue ShiftedMoment'
for mod in $mods; do cp "$run/$mod.lean" .; done
awk '$2 ~ /^[A-Za-z]+[.]lean$/ {print}' "$run/SOURCE.sha256" | shasum -a 256 -c -
for mod in $mods; do
  if grep -nE '(^|[^[:alnum:]_])(native_decide|sorry|admit|axiom)([^[:alnum:]_]|$)' "$mod.lean"; then exit 1; fi
  sh "$run/env.sh" lean -DautoImplicit=false -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1
  printf '%s\n' "$mod" >> built.log
done
sed -nE 's/^theorem ([a-zA-Z_][a-zA-Z_0-9.]*).*/Levinson.Young.\1/p' $(for mod in $mods; do echo "$mod.lean"; done) > decls.txt
test -s decls.txt
cp "$run/signature-check.txt" SignatureAudit.lean
sh "$run/env.sh" lean -DautoImplicit=false -DwarningAsError=true SignatureAudit.lean > signatures.log
{ echo 'import ShiftedMoment'; sed 's/^/#print axioms /' decls.txt; } > Audit.lean
sh "$run/env.sh" lean -DautoImplicit=false -DwarningAsError=true Audit.lean > axioms.log
python3 - <<'PY'
import re
from pathlib import Path
names = Path('decls.txt').read_text().splitlines()
rows = Path('axioms.log').read_text().splitlines()
if len(rows) != len(names) or len(set(names)) != len(names):
    raise SystemExit('Declaration inventory mismatch')
allowed = {'propext','Classical.choice','Quot.sound'}
for name, row in zip(names, rows):
    if row == f"'{name}' does not depend on any axioms":
        continue
    m = re.fullmatch(re.escape(f"'{name}' depends on axioms: ") + r"\[([^\]]*)\]",row)
    if not m or not set(m[1].split(', ')) <= allowed:
        raise SystemExit(row)
PY
sh "$run/env.sh" leanexport ShiftedMoment -- $(cat decls.txt) > proofs.ndjson
sh "$run/env.sh" nanoda_bin kernel.json > nanoda.log 2>&1
grep -E '^Checked [0-9]+ declarations with no errors$' nanoda.log
shasum -a 256 proofs.ndjson kernel.json decls.txt Audit.lean axioms.log SignatureAudit.lean signatures.log ReciprocalZeta.log DoubleResidue.log ShiftedMoment.log nanoda.log built.log version.log tool-hashes.log > RECEIPT.sha256
shasum -a 256 -c RECEIPT.sha256
if test -f "$run/RECEIPT.sha256"; then cmp "$run/RECEIPT.sha256" RECEIPT.sha256; fi
