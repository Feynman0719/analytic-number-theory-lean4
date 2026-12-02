#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d "$PWD/../control-meansquare-replay.XXXXXX")
mkdir -p "$out/Expdb/Basic" "$out/Expdb/Fourier" "$out/semantic"
cp *.lean kernel.json env.sh verify.sh replay.sh prepare_audit.py check_receipt.py LICENSE-Apache-2.0 "$out/"
cp Expdb/Basic/*.lean "$out/Expdb/Basic/"
cp Expdb/Fourier/*.lean "$out/Expdb/Fourier/"
cp semantic/Certificate.lean "$out/semantic/"
echo "$out"
sh "$out/verify.sh"
cat "$out/kernel.log"
