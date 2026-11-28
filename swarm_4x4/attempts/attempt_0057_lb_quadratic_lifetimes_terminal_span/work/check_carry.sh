#!/bin/bash
set -eu
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export LEAN_PATH="$PWD/work/olean"
proofs="$LEAN_PATH/Matmul4x4/Proofs"
lean -o "$proofs/LoomisWhitney.olean" work/LoomisWhitney.lean > work/lw-check.log 2>&1
lean -o "$proofs/ResidentCut.olean" work/ResidentCut.lean > work/resident-check.log 2>&1
lean -o "$LEAN_PATH/Matmul4x4/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean > work/lower-check.log 2>&1
