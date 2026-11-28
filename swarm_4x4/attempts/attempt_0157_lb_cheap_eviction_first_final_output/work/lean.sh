#!/bin/bash
set -eu
base=$(realpath ../../attempts/attempt_0137_*/work/olean)
export LEAN_PATH="$PWD/work/olean:$base:$(realpath ../../lean_proj/.lake/build/lib/lean)"
exec lean +leanprover/lean4:v4.36.0 "$@"
