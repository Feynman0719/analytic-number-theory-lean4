#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh env.sh lean --version > lean-version.txt
git -C ../lean-audit-v4.4ZceTa/mathlib-project/.lake/packages/mathlib rev-parse HEAD > mathlib-commit.txt
python3 prepare_audit.py
for mod in IntegralFamily Pairing Dual Convexity Localizer Windows Recovery Endpoint Interpolation LogWindow Rectangle Stage6Check
do
  echo "$mod"
  sh env.sh lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done > compile.log 2>&1
sh env.sh lean semantic/Types.lean > semantic/types.log 2>&1
sh env.sh lean -DwarningAsError=true -o Audit.olean Audit.lean > axioms.log 2>&1
names=$(sed -n 's/^#print axioms //p' Audit.lean)
sh env.sh leanexport Audit -- $names > proofs.ndjson
sh env.sh nanoda_bin kernel.json > kernel.log 2>&1
shasum -a 256 proofs.ndjson > export.sha256
gzip -1nf proofs.ndjson
python3 check_receipt.py > receipt-check.log
shasum -a 256 *.lean semantic/Types.lean env.sh check_receipt.py prepare_audit.py kernel.json verify.sh replay.sh > SHA256SUMS
shasum -a 256 -c SHA256SUMS > source-check.log
