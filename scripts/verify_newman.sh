#!/bin/sh
set -eu

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd -P)
SRC="$ROOT/lean/newman-conjecture"
BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT

echo "Building Strong Newman's Conjecture (34 modules) in $BUILD ..."
cp "$SRC"/*.lean "$SRC/kernel.json" "$BUILD/"

BASE_LEAN_PATH=$(cd "$ROOT" && lake env printenv LEAN_PATH)
export LEAN_PATH="$BUILD:$BASE_LEAN_PATH"
cd "$BUILD"

for m in NewmanDef KernelBounds GammaAvg HeatBridge ThetaDifferential ThetaReflection MellinBridge ThetaSum ThetaDecay TimeZero DirichletAverage GaussianShift GammaSeries PrefactorDerivative HeatEntire ZeroCount ZeroCriterion DigammaLimit DigammaBound GammaSlope GammaTail SaddleScale GaussianLine XiLine LineRecurrence LineSlope RelativeLimit Profile FiniteOrderZero ProfileZero MovingProfile ZeroTransfer NewmanMain Audit; do
  echo "  Building $m"
  lean -DwarningAsError=true -DautoImplicit=false -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
done

python3 - <<'PY'
import re
from pathlib import Path
src = Path("Audit.lean").read_text()
decls = re.findall(r"^#print axioms (\S+)", src, re.M)
log = Path("Audit.log").read_text()
assert len(decls) == len(set(decls))
for name in decls:
    found = re.search(re.escape("'" + name + "' depends on axioms: [") + r"([^\]]*)\]", log)
    assert found and set(found[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, name
print(f"PASS: Allowed axiom lists checked for {len(decls)} declarations.")
PY

if command -v nanoda_bin >/dev/null 2>&1 && [ -x "$ROOT/.lake/packages/lean4export/.lake/build/bin/lean4export" ]; then
  decls=$(sed -n 's/^#print axioms //p' Audit.lean)
  "$ROOT/.lake/packages/lean4export/.lake/build/bin/lean4export" Audit -- $decls > proofs.ndjson
  nanoda_bin kernel.json
  echo "PASS: Independent nanoda_bin kernel check succeeded."
else
  echo "NOTE: nanoda_bin or lean4export not found in PATH/.lake; skipping independent kernel export."
fi
