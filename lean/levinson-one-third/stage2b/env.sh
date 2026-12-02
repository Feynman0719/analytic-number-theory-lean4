#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
stage="$here/../levinson-stage2a.tu8o1a"
case "$PWD" in
  "$here"/replay.*) paths="$PWD:$stage" ;;
  *) paths="$PWD:$here:$stage" ;;
esac
exec sh "$stage/env.sh" sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec "$@"' stage2b "$paths" "$@"
