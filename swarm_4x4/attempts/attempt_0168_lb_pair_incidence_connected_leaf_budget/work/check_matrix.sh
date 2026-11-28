#!/bin/bash
set -eu
export LEAN_PATH="$PWD/work/matrix"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
