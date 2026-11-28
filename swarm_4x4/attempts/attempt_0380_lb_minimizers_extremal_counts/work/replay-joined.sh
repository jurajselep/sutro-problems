#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
attempt=$PWD
project=$(cat work/clean.path)
cp candidate/lean/Matmul4x4/LowerBound.lean "$project/Matmul4x4/"
cp candidate/lean/Matmul4x4/Proofs/SharedTrace448.lean "$project/Matmul4x4/Proofs/"
cd "$project"
time lake build Matmul4x4
lake env lean "$attempt/work/Audit.lean"
lake env lean Matmul4x4/Locked/CheckGate.lean
