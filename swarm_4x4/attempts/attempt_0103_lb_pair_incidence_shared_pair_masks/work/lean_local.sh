#!/usr/bin/env bash
set -eu
export LEAN_PATH="$PWD/work/leanlib"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
