#!/bin/sh
set -eu
cd "$(dirname "$0")"
root=$(cd ../.. && pwd)
export PATH="$root/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
libs=$(python3 -c 'from pathlib import Path; import sys; print(":".join(str(p/".lake/build/lib/lean") for p in sorted(Path(sys.argv[1]).iterdir()) if p.is_dir()))' "$root/.runs/lean-audit-v4.4ZceTa/mathlib-project/.lake/packages")
export LEAN_PATH="$PWD:$root/.runs/control-short-primes.1YDL9E:$root/.runs/control-short-primes.KkpNGY:$root/.runs/control-short-primes.bt0WOv:$root/.runs/control-short-primes.Yu3rjs:$root/.runs/control-stage6.9mTAxi:$root/.runs/control-gabriel.sgPYw1:$root/.runs/control-fourth.3Gkple:$root/.runs/control-meansquare.l9S8BC:$root/.runs/control-littlewood.TQHlvl:$libs"
exec "$@"
