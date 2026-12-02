#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh env.sh lean --version > lean-version.txt
git -C ../lean-audit-v4.4ZceTa/mathlib-project/.lake/packages/mathlib rev-parse HEAD > mathlib-commit.txt
python3 prepare_audit.py
for mod in Expdb/Basic/Definitions Expdb/Fourier/Bump Expdb/Fourier/L2Integral FiniteMean Blocks ZetaMajor RightMean Weighted MobiusCancel Sieve Coefficients SharpMean
do
  echo "$mod"
  sh env.sh lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done > compile.log 2>&1
sh env.sh lean -DwarningAsError=true -o semantic/Certificate.olean semantic/Certificate.lean > semantic/certificate.log 2>&1
sh env.sh lean semantic/Types.lean > semantic/types.log 2>&1
sh env.sh lean -DwarningAsError=true -o Audit.olean Audit.lean > axioms.log 2>&1
names=$(sed -n 's/^#print axioms //p' Audit.lean)
sh env.sh leanexport Audit -- $names > proofs.ndjson
sh env.sh nanoda_bin kernel.json > kernel.log 2>&1
shasum -a 256 proofs.ndjson > export.sha256
gzip -1nf proofs.ndjson
shasum -a 256 *.lean Expdb/Basic/*.lean Expdb/Fourier/*.lean semantic/*.lean env.sh verify.sh replay.sh prepare_audit.py check_receipt.py kernel.json > SHA256SUMS
python3 check_receipt.py > receipt-check.log
shasum -a 256 -c SHA256SUMS > source-check.log
