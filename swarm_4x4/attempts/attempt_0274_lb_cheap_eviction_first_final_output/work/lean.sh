#!/usr/bin/env bash
set -eu
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
cache=../attempt_0254_lb_cheap_eviction_first_final_output/work/olean
export LEAN_PATH="$PWD/work/olean:$PWD/$cache"
exec lean --root=candidate/lean "$@"
