#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export LEAN_PATH="$PWD/work/olean"
lean --root=candidate/lean -o work/olean/Matmul4x4/Proofs/NestedPivotResidency.olean candidate/lean/Matmul4x4/Proofs/NestedPivotResidency.lean
lean --root=candidate/lean -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
lean work/Audit.lean
