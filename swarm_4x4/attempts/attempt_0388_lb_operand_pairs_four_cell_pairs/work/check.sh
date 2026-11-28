#!/bin/bash
set -eu
for module in CheapScan NearTierCovers; do
  work/lean.sh -o "work/olean/Matmul4x4/Proofs/$module.olean" \
    "candidate/lean/Matmul4x4/Proofs/$module.lean" >"work/$module.log" 2>&1
done
work/lean.sh -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean >work/lower.log 2>&1
work/lean.sh work/Audit.lean >work/audit.log 2>&1
work/lean.sh work/CheckGate.lean >work/gate.log 2>&1
