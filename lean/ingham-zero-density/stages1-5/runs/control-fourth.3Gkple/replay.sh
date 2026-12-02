#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d "$PWD/../control-fourth-replay.XXXXXX")
mkdir -p "$out/semantic"
cp *.lean *.py kernel.json env.sh verify.sh replay.sh LICENSE-Apache-2.0 "$out/"
echo "$out"
sh "$out/verify.sh"
cat "$out/kernel.log"
