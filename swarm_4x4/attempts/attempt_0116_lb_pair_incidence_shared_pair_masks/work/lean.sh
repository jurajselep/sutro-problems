#!/usr/bin/env bash
export LEAN_PATH="$PWD/work/cache"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
