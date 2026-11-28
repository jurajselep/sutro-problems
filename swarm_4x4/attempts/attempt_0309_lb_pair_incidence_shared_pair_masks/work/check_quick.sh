#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
export LEAN_PATH="$PWD/work/olean"
lean +leanprover/lean4:v4.36.0 -o work/olean/Matmul4x4/Proofs/ExceptionalParityPath.olean candidate/lean/Matmul4x4/Proofs/ExceptionalParityPath.lean
