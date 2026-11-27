#!/bin/bash
set -eu
root=$PWD
cd ../../lean_proj
LEAN_PATH="$root/work/lean:$PWD/.lake/build/lib/lean" lean "$@" --root="$root/work/lean" "$root/work/lean/Matmul4x4/Proofs/ResidentCut.lean"
