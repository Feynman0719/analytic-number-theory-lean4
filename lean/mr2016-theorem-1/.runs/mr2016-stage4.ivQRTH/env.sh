#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
exec sh "$here/../control-storage.YYtnzr/cache-env.sh" track-a sh -ec 'export LEAN_PATH="$PWD:$1:$2:$3:$LEAN_PATH"; shift 3; exec "$@"' sh "$here/../mr2016-stage3.XtfJoy" "$here/../mr2016-stage2.9SlUDb" "$here/../mr2016-stage1.okFdnk" "$@"
