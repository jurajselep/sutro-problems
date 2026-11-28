#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
bash work/check.sh
rm -f work/olean/Matmul4x4/LowerBound.olean
bash work/check.sh -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
bash work/check.sh work/Audit.lean
bash work/check.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
