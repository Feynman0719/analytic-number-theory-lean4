#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
exec sh "$here/../levinson-stage2b.IUr5pp/env.sh" "$@"
