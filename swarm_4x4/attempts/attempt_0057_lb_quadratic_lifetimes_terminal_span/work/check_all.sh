#!/bin/bash
set -eu
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export LEAN_PATH="$PWD/work/olean"
proofs="$LEAN_PATH/Matmul4x4/Proofs"
for proof in FourUse CreationCluster ExactProducts UntouchedRank DistinctOperandList CharacterRows FreshForms CheapScan CheapForms CopyChargeCounts CopyCharge CleanBasis OperandMixing LoomisWhitney CutwidthM1 ResidentCut; do
    lean -o "$proofs/$proof.olean" "candidate/lean/Matmul4x4/Proofs/$proof.lean" > "work/rebuild-$proof.log" 2>&1
done
lean -o "$LEAN_PATH/Matmul4x4/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean > work/lower-check.log 2>&1
lean work/CutAudit.lean > work/cut-audit.log 2>&1
