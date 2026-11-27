#!/bin/bash
set -eu
attempt=$(realpath "$(dirname "$0")/..")
project=$(realpath "$attempt/../../lean_proj")
mkdir -p "$attempt/work/lib/Matmul4x4/Proofs"
export LEAN_PATH="$attempt/work/lib:$attempt/work/incidence:$project/.lake/build/lib/lean"
cd "$attempt/candidate/lean"
lean +leanprover/lean4:v4.36.0 -o "$attempt/work/lib/$1.olean" "$1.lean"
