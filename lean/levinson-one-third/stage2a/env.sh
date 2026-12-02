#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
exec sh "$here/../control-storage.YYtnzr/cache-env.sh" track-a sh -c 'stage1=$1; shift; export LEAN_PATH="$PWD:$stage1:$LEAN_PATH"; exec "$@"' stage2a "$here/../levinson-stage1.BLDvlc" "$@"
