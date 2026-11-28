#!/bin/bash
set -eu
d=$(cd "$(dirname "$0")/.." && pwd)
p=$(dirname "$d")
base=$(realpath "$p"/attempt_0128*/work/cache)
export LEAN_PATH="$d/work/check:$(realpath "$p"/attempt_0100*/work/check):$base"
lean +leanprover/lean4:v4.36.0 --root="$d/candidate/lean" -o "$d/work/StrictTierCovers.olean" "$d/candidate/lean/Matmul4x4/Proofs/StrictTierCovers.lean"
