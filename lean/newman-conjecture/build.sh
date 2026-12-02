#!/bin/sh
set -eu
cd "$(dirname "$0")"
for module in "$@"; do
  sh ../levinson-final.fVzy9c/env.sh lean -DwarningAsError=true -DautoImplicit=false -o "$module.olean" "$module.lean"
done
