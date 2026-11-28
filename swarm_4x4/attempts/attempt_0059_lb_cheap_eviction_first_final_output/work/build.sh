#!/bin/bash
set -eu
mod="$PWD/candidate/lean/Matmul4x4"
cache="$PWD/work/cache/Matmul4x4"
bash work/check.sh -o "$cache/Proofs/ResidentCut.olean" "$mod/Proofs/ResidentCut.lean" > work/ResidentCut.log 2>&1
bash work/check.sh -o "$cache/LowerBound.olean" "$mod/LowerBound.lean" > work/LowerBound.log 2>&1
bash work/check.sh "$PWD/../../lean_proj/Matmul4x4/Locked/CheckGate.lean" > work/gate.log 2>&1
