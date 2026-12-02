#!/bin/sh
set -eu
run=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$run"
shasum -a 256 -c SOURCE.sha256
shasum -a 256 -c DEPENDENCIES.sha256 >/dev/null
for stage in ../levinson-stage1.BLDvlc ../levinson-stage2a.tu8o1a ../levinson-stage2b.IUr5pp; do
  (cd "$stage" && shasum -a 256 -c SOURCE.sha256 >/dev/null)
done
(cd ../control-storage.YYtnzr && shasum -a 256 -c CACHE.sha256 >/dev/null)
packages=$(cd ../lean-audit-v4.4ZceTa/mathlib-project/.lake/packages && pwd)
export MATHLIB_PACKAGES="$packages"
rev=$(git -C "$packages/mathlib" rev-parse HEAD)
test "$rev" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
build=$(mktemp -d "$run/replay.XXXXXX")
cd "$build"
echo "$build"
runlean() { sh "$run/env.sh" lean -DautoImplicit=false -DwarningAsError=true "$@"; }
sh "$run/env.sh" lean --version > version.log
grep -F 'version 4.36.0' version.log
printf 'Mathlib %s\n' "$rev" >> version.log
for cmd in lean leanexport nanoda_bin; do
  binary=$(sh "$run/env.sh" sh -c 'command -v "$1"' sh "$cmd")
  shasum -a 256 "$binary" | awk -v cmd="$cmd" '{print $1 "  " cmd}' >> tool-hashes.log
done
mods='LengthWindow CauchyWindow MomentIntegrand MomentKernel DifferentiateMoment SmoothBlock BlockSandwich RemoveWeight ParameterCertificate LevinsonFinal'
for m in $mods; do cp "$run/$m.lean" .; done
cp "$run/SignatureAudit.lean" "$run/kernel.json" .
awk '$2 ~ /[.]lean$/ || $2 == "kernel.json" {print}' "$run/SOURCE.sha256" | shasum -a 256 -c -
python3 - <<'PY'
import re
from pathlib import Path
for path in sorted(Path('.').glob('*.lean')):
    if re.search(r'\b(sorry|admit|axiom|native_decide)\b',path.read_text()):
        raise SystemExit(f'Unexpected proof input in {path}')
PY
for m in $mods; do
  runlean -o "$m.olean" "$m.lean" > "$m.log" 2>&1
  echo "$m" | tee -a built.log
done
runlean SignatureAudit.lean > signatures.log 2>&1
python3 - <<'PY'
from pathlib import Path
import re
names=[]
for m in Path('built.log').read_text().splitlines():
    s=Path(m+'.lean').read_text()
    ns=re.search(r'^namespace (\S+)$',s,re.M)[1]
    names.extend(ns+'.'+n for n in re.findall(r'^(?:@\[[^\n]+?\]\s*)?theorem (\w+)',s,re.M))
final='Levinson.proportion_gt_one_third'
if not names or names.count(final)!=1 or len(set(names))!=len(names):
    raise SystemExit('Unexpected declaration inventory')
Path('decls.txt').write_text(''.join(n+'\n' for n in names))
Path('Audit.lean').write_text('import LevinsonFinal\n'+''.join('#print axioms '+n+'\n' for n in names))
PY
runlean Audit.lean > axioms.log 2>&1
python3 - <<'PY'
from pathlib import Path
import re
allowed={'propext','Classical.choice','Quot.sound'}
names=Path('decls.txt').read_text().splitlines()
rows=Path('axioms.log').read_text().splitlines()
if len(rows)!=len(names):
    raise SystemExit('Missing axiom report')
for n,row in zip(names,rows):
    if row==f"'{n}' does not depend on any axioms":
        actual=set()
    else:
        match=re.fullmatch(re.escape(f"'{n}' depends on axioms: ")+r"\[([^\]]*)\]",row)
        if not match:
            raise SystemExit(row)
        actual=set(match[1].split(', '))
    if actual-allowed or (n=='Levinson.proportion_gt_one_third' and actual!=allowed):
        raise SystemExit(row)
PY
sh "$run/env.sh" leanexport LevinsonFinal -- $(cat decls.txt) > proofs.ndjson
sh "$run/env.sh" nanoda_bin kernel.json > nanoda.log 2>&1
grep -E '^Checked [1-9][0-9]* declarations with no errors$' nanoda.log
shasum -a 256 proofs.ndjson kernel.json decls.txt Audit.lean axioms.log SignatureAudit.lean signatures.log built.log version.log tool-hashes.log nanoda.log $(for m in $mods; do echo "$m.log"; done) > RECEIPT.sha256
shasum -a 256 -c RECEIPT.sha256
if test -f "$run/RECEIPT.sha256"; then cmp "$run/RECEIPT.sha256" RECEIPT.sha256; fi
