#!/bin/sh
set -eu
stage=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
final=$(cd "$stage/../levinson-final.fVzy9c" && pwd)
exec sh "$final/env.sh" sh -c 'export LEAN_PATH="$PWD:$1:$2:$LEAN_PATH"; shift 2; exec "$@"' conrey "$stage" "$final" "$@"
