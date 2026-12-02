#!/bin/sh
set -eu
cd "$(dirname "$0")"
run_dir=$(mktemp -d "$PWD/../control-short-primes.replay.XXXXXX")
for f in $(cat modules.txt); do cp "$f.lean" "$run_dir/"; done
cp env.sh kernel.json build.py inventory.py certify.py basis.sha256 SOURCE.sha256 "$run_dir/"
cd "$run_dir"
shasum -a 256 -c SOURCE.sha256 > source-check.log
python3 certify.py > verification.log 2>&1 || { cat verification.log; exit 1; }
cat verification.log
pwd
