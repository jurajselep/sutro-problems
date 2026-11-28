#!/usr/bin/env bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export LEAN_PATH="$PWD/work/olean"
exec lean --root=candidate/lean "$@"
