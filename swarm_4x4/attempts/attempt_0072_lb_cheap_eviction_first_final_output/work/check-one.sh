#!/usr/bin/env bash
set -eu
export LEAN_PATH="$PWD/work/check"
mod="$1"
lean +leanprover/lean4:v4.36.0 --root=candidate/lean -o "work/check/Matmul4x4/$mod.olean" "candidate/lean/Matmul4x4/$mod.lean"
