#!/bin/bash
set -eu
attempt=$PWD
base=$(realpath ../../lean_proj)
extras=$(realpath ../attempt_0033_*/work/cache)
export LEAN_PATH="$attempt/work/cache:$base/.lake/build/lib/lean:$extras"
cd "$base"
lean --root="$attempt/candidate/lean" "$@"
