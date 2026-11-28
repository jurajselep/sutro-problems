#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
proofs=candidate/lean/Matmul4x4/Proofs
objects=work/obj/Matmul4x4
bash work/lean.sh -o "$objects/Proofs/NearTwinLeaves.olean" "$proofs/NearTwinLeaves.lean"
if [ -L "$objects/LowerBound.olean" ]; then unlink "$objects/LowerBound.olean"; fi
bash work/lean.sh -o "$objects/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean
bash work/lean.sh work/Audit.lean | tee work/audit.log
bash work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean | tee work/gate.log
python3 work/cherry_witness.py
bash work/lean.sh work/CherryWitness.lean | tee work/witness_lean.log
