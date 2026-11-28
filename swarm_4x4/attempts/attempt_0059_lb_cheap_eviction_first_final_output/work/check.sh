#!/bin/bash
set -eu
attempt=$PWD
base=$(realpath ../../lean_proj)
cache=$(realpath ../attempt_0051_*/work/basis)
export LEAN_PATH="$attempt/work/cache:$cache:$base/.lake/build/lib/lean"
cd "$base"
lean --root="$attempt/candidate/lean" "$@"
