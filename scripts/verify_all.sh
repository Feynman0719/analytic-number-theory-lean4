#!/bin/sh
set -eu

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd -P)
cd "$ROOT"

sh scripts/static_scan.sh
python3 -I -O lean/pritsker-problem-1-4/verify_numeric.py
python3 scripts/verify_all.py "$@"
