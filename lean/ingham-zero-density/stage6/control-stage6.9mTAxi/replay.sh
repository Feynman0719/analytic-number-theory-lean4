#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d "$PWD/../control-stage6.replay.XXXXXX")
cp *.lean *.py env.sh verify.sh replay.sh kernel.json "$out/"
echo "$out"
sh "$out/verify.sh"
cat "$out/kernel.log" "$out/receipt-check.log"
