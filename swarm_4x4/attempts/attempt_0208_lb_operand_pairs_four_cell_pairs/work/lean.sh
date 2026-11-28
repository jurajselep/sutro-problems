#!/bin/bash
set -eu
cache=$(echo ../attempt_0146_*/work/clean_source_replay/.lake/build/lib/lean)
export LEAN_PATH="$(realpath work/obj):$(realpath "$cache")"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
