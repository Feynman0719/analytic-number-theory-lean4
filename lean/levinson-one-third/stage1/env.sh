#!/bin/sh
set -eu
run=$(CDPATH= cd "$(dirname "$0")" && pwd)
exec sh "$run/../control-storage.YYtnzr/cache-env.sh" track-a sh -c 'export LEAN_PATH="$PWD:$LEAN_PATH"; exec "$@"' stage1 "$@"
