#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root=$(realpath ../..)
project=$(cat work/clean.path)
cp candidate/lean/Matmul4x4/Proofs/{NestedResidency,DerivativeResidency}.lean "$project/Matmul4x4/Proofs/"
cp candidate/lean/Matmul4x4/LowerBound.lean "$project/Matmul4x4/"
cp work/Audit.lean "$project/"
cd "$project"
time lake build Matmul4x4
lake env lean Audit.lean
lake env lean Matmul4x4/Locked/CheckGate.lean
sha256sum Matmul4x4/Locked/{Spec,CheckGate}.lean
