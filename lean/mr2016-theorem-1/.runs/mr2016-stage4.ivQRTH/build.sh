#!/bin/sh
set -eu
sh ./env.sh lean -DwarningAsError=true -o "$1.olean" "$1.lean" > "$1.log" 2>&1
