#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d "$PWD/../control-littlewood-replay.XXXXXX")
cp *.lean kernel.json env.sh dependencies.sh prepare.py verify.sh replay.sh "$out/"
echo "$out"
sh "$out/verify.sh"
cat "$out/kernel.log"
