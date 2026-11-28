#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for module in Proofs/RankLossGates Proofs/RankLossBoundary Proofs/PivotObservation Proofs/PivotArrival LowerBound; do
  bash work/lean.sh -o "work/olean/Matmul4x4/$module.olean" "candidate/lean/Matmul4x4/$module.lean"
done
bash work/lean.sh work/Audit.lean
bash work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
