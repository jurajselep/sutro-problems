#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
base=$(realpath ../../attempts/attempt_0196*/work/replay/.lake/build/lib/lean)
mkdir -p work/obj/Matmul4x4/Proofs
if [ ! -e work/obj/Matmul4x4/Proofs/PhysicalBranchTotals.olean ]; then cp -as --update=none "$base"/. work/obj/; fi
export LEAN_PATH="$PWD/work/obj:$base"
toolchain=$(cat ../../lean_proj/lean-toolchain)
lean "+$toolchain" -j1 "$@"
