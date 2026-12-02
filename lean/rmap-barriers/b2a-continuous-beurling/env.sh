#!/bin/sh
set -eu
run=$(CDPATH= cd "$(dirname "$0")" && pwd)
base=$(CDPATH= cd "$run/../.." && pwd)
packages="$base/.runs/lean-audit-v4.4ZceTa/mathlib-project/.lake/packages"
export PATH="$base/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
LEAN_PATH="${RMAP_BUILD:-$run}"
for p in "$packages"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
export LEAN_PATH
exec "$@"
