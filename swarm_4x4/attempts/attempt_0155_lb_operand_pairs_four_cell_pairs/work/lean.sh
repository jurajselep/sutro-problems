#!/bin/sh
set -eu
export LEAN_PATH="$PWD/work/olean"
lean +leanprover/lean4:v4.36.0 --root=candidate/lean "$@"
