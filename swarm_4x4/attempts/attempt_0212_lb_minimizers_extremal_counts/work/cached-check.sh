#!/bin/bash
set -euo pipefail
export LEAN_PATH="$PWD/work/cached"
for m in HighOperandLog CopyCharge NearTierCovers UntouchedRank FourCellHall FiveFamilyProgram FiveFamilyGraph; do
  lean -o "work/cached/Matmul4x4/Proofs/$m.olean" "candidate/lean/Matmul4x4/Proofs/$m.lean"
done
lean -o work/cached/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
