#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh env.sh lean --version > lean-version.txt
git -C ../lean-audit-v4.4ZceTa/mathlib-project/.lake/packages/mathlib rev-parse HEAD > mathlib-commit.txt
python3 prepare.py
sh dependencies.sh > dependencies.log 2>&1
for mod in GrowthInput Littlewood Edges Branch Formula ZetaRectangle Boundary JensenEdge Actual WeightShift Detector Mollifier DetectorEdges RightEdge
do
  sh env.sh lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done > compile.log 2>&1
sh env.sh lean -DwarningAsError=true -o Audit.olean Audit.lean > axioms.log 2>&1
names=$(sed -n 's/^#print axioms //p' Audit.lean)
sh env.sh leanexport Audit -- $names > proofs.ndjson
sh env.sh nanoda_bin kernel.json > kernel.log 2>&1
shasum -a 256 proofs.ndjson > export.sha256
shasum -a 256 *.lean PrimeNumberTheoremAnd/*.lean PrimeNumberTheoremAnd/Mathlib/Analysis/Meromorphic/*.lean kernel.json verify.sh replay.sh dependencies.sh prepare.py env.sh > SHA256SUMS
gzip -1nf proofs.ndjson
