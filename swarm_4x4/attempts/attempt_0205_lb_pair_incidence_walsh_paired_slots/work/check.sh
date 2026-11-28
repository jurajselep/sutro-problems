#!/bin/bash
set -eu
export LEAN_PATH="$PWD/work/obj"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" --root=candidate/lean "$@"
