#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
proofs=candidate/lean/Matmul4x4/Proofs
objects=work/obj/Matmul4x4
bash work/lean.sh -o "$objects/Proofs/NearBranchLine.olean" "$proofs/NearBranchLine.lean"
if [ -L "$objects/LowerBound.olean" ]; then unlink "$objects/LowerBound.olean"; fi
bash work/lean.sh -o "$objects/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean
bash work/lean.sh work/Audit.lean | tee work/audit.log
bash work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean | tee work/gate.log
python3 work/line_witness.py
bash work/lean.sh work/LineWitness.lean | tee work/line_witness_lean.log
python3 work/near_masks.py
python3 work/frontier_mask.py > work/frontier_mask.log
