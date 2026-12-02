#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d "$PWD/../control-gabriel-replay.XXXXXX")
mkdir -p "$out/semantic"
cp *.lean *.py kernel.json env.sh verify.sh replay.sh "$out/"
echo "$out"
sh "$out/verify.sh"
cat "$out/kernel.log"
