#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
export LEAN_PATH="$(realpath work/obj)"
lean "+$(cat ../../lean_proj/lean-toolchain)" -j1 --root=candidate/lean -o "work/obj/Matmul4x4/Proofs/$1.olean" "candidate/lean/Matmul4x4/Proofs/$1.lean"
