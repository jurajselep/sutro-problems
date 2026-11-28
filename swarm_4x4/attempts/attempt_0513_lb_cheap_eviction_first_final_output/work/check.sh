#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
bash work/lean.sh -o work/olean/Matmul4x4/Proofs/FiniteEventResidency.olean candidate/lean/Matmul4x4/Proofs/FiniteEventResidency.lean
bash work/lean.sh -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
bash work/lean.sh work/Audit.lean
bash work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
