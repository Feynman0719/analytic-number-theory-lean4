#!/bin/sh
set -eu
cd "$(dirname "$0")"
exec sh ../control-storage.YYtnzr/cache-env.sh track-a sh -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"; lean -DwarningAsError=true -o "$1.olean" "$1.lean"' sh "$1"
