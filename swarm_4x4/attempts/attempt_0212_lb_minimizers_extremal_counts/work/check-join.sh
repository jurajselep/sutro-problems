#!/bin/bash
set -euo pipefail
export LEAN_PATH="$PWD/work/cached"
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
for m in FiveFamilyProgram FiveFamilyGraph FiveFamilyCuts; do
 "$lean" -o "work/cached/Matmul4x4/Proofs/$m.olean" "candidate/lean/Matmul4x4/Proofs/$m.lean"
done
"$lean" -o work/cached/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
"$lean" work/clean/Matmul4x4/Locked/CheckGate.lean
