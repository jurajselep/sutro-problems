#!/usr/bin/env bash
set -eu
base=(../attempt_0032*)
export LEAN_PATH="$PWD/work/oleans:$PWD/${base[0]}/work/build/.lake/build/lib/lean"
toolchain=$(cat ../../lean_proj/lean-toolchain)
lean "+$toolchain" "$@"
