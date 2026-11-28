#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
old=$(echo ../attempt_0085_lb_quadratic_lifetimes_*/work/lean-cache)
export LEAN_PATH="$PWD/work/check:$(realpath "$old")"
mkdir -p work/check/Matmul4x4/Proofs
lean +leanprover/lean4:v4.36.0 --root=candidate/lean -o work/check/Matmul4x4/Proofs/SuffixSeparator.olean candidate/lean/Matmul4x4/Proofs/SuffixSeparator.lean
