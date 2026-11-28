#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source work/env.sh
proof=candidate/lean/Matmul4x4/Proofs/DistinctNearLeaves.lean
lower=candidate/lean/Matmul4x4/LowerBound.lean
rm -f work/cache/Matmul4x4/LowerBound.olean
lean -o work/cache/Matmul4x4/Proofs/DistinctNearLeaves.olean "$proof"
lean -o work/cache/Matmul4x4/LowerBound.olean "$lower"
lean work/Audit.lean
lean ../../attempts/attempt_0602*/work/test/Matmul4x4/Locked/CheckGate.lean
