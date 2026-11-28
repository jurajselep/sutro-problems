#!/bin/bash
set -eu
cache=$(echo ../attempt_0100_lb_quadratic_lifetimes_*/work/clean-project/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$(realpath "$cache")"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" --root=candidate/lean "$@"
