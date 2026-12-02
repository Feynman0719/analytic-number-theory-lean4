#!/bin/sh
set -eu
exec sh ./env.sh lean -DwarningAsError=true -o "$1.olean" "$1.lean"
