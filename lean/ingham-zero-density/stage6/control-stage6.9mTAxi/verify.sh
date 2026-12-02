#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh env.sh lean --version > lean-version.txt
git -C ../lean-audit-v4.4ZceTa/mathlib-project/.lake/packages/mathlib rev-parse HEAD > mathlib-commit.txt
test "$(cat mathlib-commit.txt)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
python3 prepare.py > signature-text.log
for mod in Mass Powers Interior JensenCount TotalCount Closure TargetDraft Signature
do
  echo "$mod"
  sh env.sh lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done > compile.log 2>&1
sh env.sh lean -DwarningAsError=true -o Audit.olean Audit.lean > axioms.log 2>&1
names=$(cut -f2 declarations.tsv)
sh env.sh leanexport Audit -- $names > proofs.ndjson
sh env.sh nanoda_bin kernel.json > kernel.log 2>&1
shasum -a 256 proofs.ndjson > export.sha256
gzip -1nf proofs.ndjson
python3 check_receipt.py > receipt-check.log
shasum -a 256 *.lean kernel.json env.sh prepare.py check_receipt.py verify.sh replay.sh > SHA256SUMS
shasum -a 256 -c SHA256SUMS > source-check.log
