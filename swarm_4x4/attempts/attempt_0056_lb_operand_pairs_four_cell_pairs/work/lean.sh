#!/bin/bash
set -e
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0051_lb_copy_charge_clean_directions/work/basis)
cache=$(realpath ../../lean_proj/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$base:$cache"
lean +leanprover/lean4:v4.36.0 "$@"
