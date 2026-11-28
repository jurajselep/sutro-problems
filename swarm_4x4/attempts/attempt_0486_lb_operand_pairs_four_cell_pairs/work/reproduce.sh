#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
cache=$(realpath ../attempt_0196_*/work/replay/.lake/build/lib/lean)
mkdir -p work/olean/Matmul4x4
if [[ ! -e work/olean/Matmul4x4/Locked/Spec.olean ]]; then
  cp -as "$cache/Matmul4x4/." work/olean/Matmul4x4/
fi
python3 work/four_cell_matching.py | tee work/matching.log
python3 work/generate_certificate.py
cmp work/MixedSupplyRows.lean candidate/lean/Matmul4x4/Proofs/MixedSupplyRows.lean
PYTHONPATH=../../.. python3 work/replay_trace.py | tee work/trace.log
for module in MixedSupply MixedSupplyRows; do
  work/lean.sh -o "work/olean/Matmul4x4/Proofs/$module.olean" \
    "candidate/lean/Matmul4x4/Proofs/$module.lean"
done
if [[ -L work/olean/Matmul4x4/LowerBound.olean ]]; then
  unlink work/olean/Matmul4x4/LowerBound.olean
fi
work/lean.sh -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
work/lean.sh work/Audit.lean | tee work/audit.log
work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean | tee work/gate.log
