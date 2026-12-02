#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh env.sh lean --version > lean-version.txt
sh env.sh lean TargetDraft.lean > draft.log 2>&1
sh env.sh lean -DwarningAsError=true -o ZeroCount.olean ZeroCount.lean > compile.log 2>&1
sh env.sh leanexport ZeroCount -- Ingham.zeroRegion_finite Ingham.multiplicity_spec Ingham.zeroCount_le_iff > proofs.ndjson
sh env.sh nanoda_bin kernel.json > kernel.log 2>&1
shasum -a 256 TargetDraft.lean ZeroCount.lean ZeroCount.olean kernel.json proofs.ndjson > SHA256SUMS
gzip -1nf proofs.ndjson
