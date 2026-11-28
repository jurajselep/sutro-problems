#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
here=$PWD
base=$(realpath ../attempt_0190*/work/obj)
leanexec=$(cd ../../lean_proj && elan which lean)
export LEAN_PATH="$here/work/obj:$base"
mod=$1
"$leanexec" -R "$here/candidate/lean" "$here/candidate/lean/Matmul4x4/Proofs/$mod.lean" -o "$here/work/obj/Matmul4x4/Proofs/$mod.olean"
