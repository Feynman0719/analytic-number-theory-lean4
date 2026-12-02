#!/bin/sh
set -eu
cache=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
repo=$(cd "$cache/../.." && pwd)
case "$1" in
ingham) paths="$cache/ingham";;
track-a) paths="$cache/track-a:$cache/ingham";;
*) echo 'usage: cache-env.sh ingham|track-a COMMAND ...' >&2; exit 2;;
esac
shift
packages=${MATHLIB_PACKAGES:-"$repo/.runs/lean-audit-v4.4ZceTa/mathlib-project/.lake/packages"}
for lib in "$packages"/*/.lake/build/lib/lean; do paths="$paths:$lib"; done
export LEAN_PATH="$paths" PATH="$repo/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
exec "$@"
