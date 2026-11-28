#!/bin/bash
set -eu
d=$(cd "$(dirname "$0")/.." && pwd)
p=$(dirname "$d")
base=$(realpath "$p"/attempt_0100*/work/check)
export LEAN_PATH="$base"
lean +leanprover/lean4:v4.36.0 --root="$d/candidate/lean" -o "$d/work/SaturatedLeafRows.olean" "$d/candidate/lean/Matmul4x4/Proofs/SaturatedLeafRows.lean"
