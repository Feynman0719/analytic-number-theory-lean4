#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
project=$(CDPATH= cd -- "$src/../.." && pwd -P)
bin="$project/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
packages="$project/.runs/lean-audit-v4.4ZceTa/mathlib-project/.lake/packages"
build=$(mktemp -d "$src/replay.XXXXXX")
echo "Replay directory $build"
cd "$build"
"$bin/lean" --version
rev=$(git -C "$packages/mathlib" rev-parse HEAD)
test "$rev" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
echo "Mathlib $rev"
shasum -a 256 "$bin/lean" "$bin/leanexport" "$bin/nanoda_bin"
LEAN_PATH=$build
for p in "$packages"/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$p"
done
export LEAN_PATH
cp "$src"/*.lean "$src/kernel.json" .
scan=0
rg -n '\b(sorry|admit|axiom|opaque|unsafe|partial|native_decide|implemented_by|extern|trustCompiler)\b' -- *.lean || scan=$?
test "$scan" = 1
echo "Prohibited token matches = 0"
for m in NewmanDef KernelBounds GammaAvg HeatBridge ThetaDifferential ThetaReflection MellinBridge ThetaSum ThetaDecay TimeZero DirichletAverage GaussianShift GammaSeries PrefactorDerivative HeatEntire ZeroCount ZeroCriterion DigammaLimit DigammaBound GammaSlope GammaTail SaddleScale GaussianLine XiLine LineRecurrence LineSlope RelativeLimit Profile FiniteOrderZero ProfileZero MovingProfile ZeroTransfer NewmanMain Audit; do
  echo "Building $m"
  "$bin/lean" -DwarningAsError=true -DautoImplicit=false -o "$m.olean" "$m.lean" > "$m.log" || { cat "$m.log"; exit 1; }
  cat "$m.log"
done
python3 - <<'PY'
import re
from pathlib import Path
src=Path('Audit.lean').read_text()
decls=re.findall(r'^#print axioms (\S+)',src,re.M)
log=Path('Audit.log').read_text()
assert len(decls)==len(set(decls))
for name in decls:
    found=re.search(re.escape("'"+name+"' depends on axioms: [")+r'([^\]]*)\]',log)
    assert found and set(found[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'},name
print('Allowed axiom lists checked for',len(decls),'declarations')
PY
decls=$(sed -n 's/^#print axioms //p' Audit.lean)
"$bin/leanexport" Audit -- $decls > proofs.ndjson
echo 'lean4export exit 0'
"$bin/nanoda_bin" kernel.json
echo 'nanoda_bin exit 0'
shasum -a 256 proofs.ndjson Audit.olean kernel.json
