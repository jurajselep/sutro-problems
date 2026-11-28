#!/bin/bash
attempts=$(realpath ..)
cache=$(find "$attempts" -path '*/attempt_0107_*/work/cached' -print -quit)
export LEAN_PATH="$(realpath work/olean):$cache:$(realpath ../../lean_proj/.lake/build/lib/lean)"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
