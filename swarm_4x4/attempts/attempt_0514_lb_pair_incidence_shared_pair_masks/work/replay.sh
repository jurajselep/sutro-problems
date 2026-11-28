#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
proofs=candidate/lean/Matmul4x4/Proofs
bash work/check.sh -o work/AllLeafFailures.olean "$proofs/AllLeafFailures.lean"
mv -f work/AllLeafFailures.olean work/olean/Matmul4x4/Proofs/AllLeafFailures.olean
bash work/check.sh -o work/olean/Matmul4x4/Proofs/SharedImageComponents.olean "$proofs/SharedImageComponents.lean"
bash work/check.sh -o work/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
mv -f work/LowerBound.olean work/olean/Matmul4x4/LowerBound.olean
bash work/check.sh work/Audit.lean
bash work/check.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
python3 work/full_intersection.py
