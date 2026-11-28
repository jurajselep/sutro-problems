#!/bin/bash
set -eu
export LEAN_PATH="$PWD/work/olean:$PWD/../../lean_proj/.lake/build/lib/lean"
lean +leanprover/lean4:v4.36.0 "$@"
