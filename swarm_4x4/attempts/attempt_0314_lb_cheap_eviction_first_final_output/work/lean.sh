#!/usr/bin/env bash
set -eu
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export LEAN_PATH="$PWD/work/olean:$PWD/../../lean_proj/.lake/build/lib/lean"
exec lean "$@"
