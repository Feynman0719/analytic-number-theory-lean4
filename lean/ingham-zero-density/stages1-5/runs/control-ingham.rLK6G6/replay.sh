#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d "$PWD/../control-ingham-replay.XXXXXX")
cp TargetDraft.lean ZeroCount.lean env.sh kernel.json verify.sh "$out"
echo "$out"
sh "$out/verify.sh"
cat "$out/kernel.log"
