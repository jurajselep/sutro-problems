#!/bin/bash
set -eu
work=$(cd "$(dirname "$0")" && pwd)
root=$(realpath "$work/../..")
cached=$(ls -d "$root"/attempt_0655*/work/olean)
prev=$(ls -d "$root"/attempt_0617*/work/olean)
base=$(ls -d "$root"/attempt_0602*/work/test/.lake/build/lib/lean)
aux=$(ls -d "$root"/attempt_0298*/work/olean)
export LEAN_PATH="$work/olean:$cached:$prev:$base:$aux"
cd "$work/../candidate/lean"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
