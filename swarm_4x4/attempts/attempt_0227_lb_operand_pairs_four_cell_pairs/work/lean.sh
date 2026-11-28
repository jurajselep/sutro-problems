#!/bin/bash
set -eu
cache=$(echo ../../attempts/attempt_0196_*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$(realpath "$cache")"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" --root=candidate/lean "$@"
