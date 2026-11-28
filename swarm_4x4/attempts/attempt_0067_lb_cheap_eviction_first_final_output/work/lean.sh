#!/bin/bash
set -eu
attempt=$PWD
base=$(realpath ../../lean_proj)
cache=$(realpath ../attempt_0056_*/work/olean)
basis=$(realpath ../attempt_0051_*/work/basis)
export LEAN_PATH="$attempt/work/olean:$cache:$basis:$base/.lake/build/lib/lean"
cd "$base"
lean --root="$attempt/candidate/lean" "$@"
