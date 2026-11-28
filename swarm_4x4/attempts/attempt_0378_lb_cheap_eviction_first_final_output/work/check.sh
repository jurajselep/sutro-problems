#!/usr/bin/env bash
set -euo pipefail
bash work/lean.sh -R candidate/lean -o work/olean/Matmul4x4/Proofs/BackwardQuadraticReads.olean candidate/lean/Matmul4x4/Proofs/BackwardQuadraticReads.lean
bash work/lean.sh -R candidate/lean -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
bash work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean | tee work/gate.log
bash work/lean.sh -o work/olean/LastControl.olean work/LastControl.lean
bash work/lean.sh -o work/olean/SparseControl.olean work/SparseControl.lean
bash work/lean.sh -o work/olean/MulControl.olean work/MulControl.lean
bash work/lean.sh -o work/olean/ChainControl.olean work/ChainControl.lean
bash work/lean.sh work/Audit.lean | tee work/audit.log
