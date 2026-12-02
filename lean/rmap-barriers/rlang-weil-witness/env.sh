#!/bin/sh
set -eu
run=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
dep=$(CDPATH= cd "$run/../rmap-b2a.vJedXG" && pwd)
RMAP_BUILD="${WEIL_BUILD:-$run}:$dep" exec sh "$dep/env.sh" "$@"
