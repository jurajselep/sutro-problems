#!/bin/bash
set -eu
mod="$PWD/candidate/lean/Matmul4x4/Proofs"
bash work/lean.sh --root="$PWD/work" -o "$PWD/work/olean/Matmul4x4/UpperBound.olean" "$PWD/work/UpperBound.lean" >work/UpperBound.log 2>&1
for f in LoomisWhitney ResidentCut; do
  bash work/lean.sh -o "$PWD/work/olean/Matmul4x4/Proofs/$f.olean" "$mod/$f.lean" > "work/$f.log" 2>&1
done
bash work/lean.sh -o "$PWD/work/olean/Matmul4x4/LowerBound.olean" "$PWD/candidate/lean/Matmul4x4/LowerBound.lean" >work/LowerBound.log 2>&1
bash work/lean.sh "$PWD/../../lean_proj/Matmul4x4/Locked/CheckGate.lean" >work/gate.log 2>&1
bash work/lean.sh "$PWD/work/Audit.lean" >work/audit.log 2>&1
