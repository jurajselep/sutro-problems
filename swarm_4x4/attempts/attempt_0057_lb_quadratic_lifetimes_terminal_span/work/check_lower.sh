#!/bin/bash
set -eu
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export LEAN_PATH="$PWD/work/olean"
proofs="$LEAN_PATH/Matmul4x4/Proofs"
for proof in ExactProducts UntouchedRank DistinctOperandList FreshForms CheapScan CheapForms CopyChargeCounts CopyCharge CleanBasis OperandMixing; do
    lean -o "$proofs/$proof.olean" "candidate/lean/Matmul4x4/Proofs/$proof.lean" > "work/check-$proof.log" 2>&1
done
lean -o "$LEAN_PATH/Matmul4x4/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean > work/lower-check.log 2>&1
lean work/CutAudit.lean > work/cut-audit.log 2>&1
