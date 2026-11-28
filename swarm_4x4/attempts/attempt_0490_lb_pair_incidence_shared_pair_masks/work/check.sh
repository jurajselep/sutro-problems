#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
mkdir -p work/obj/Matmul4x4/Proofs
cp -as --update=none "$base"/. work/obj/
export LEAN_PATH="$PWD/work/obj:$base"
lean "+$(cat ../../lean_proj/lean-toolchain)" -j1 "$@"
