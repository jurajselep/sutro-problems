#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
project=$(cat work/clean.path)
cp candidate/lean/Matmul4x4/LowerBound.lean "$project/Matmul4x4/"
cp candidate/lean/Matmul4x4/Proofs/{CheapSuffixQuotient,NestedBarrierReserve}.lean "$project/Matmul4x4/Proofs/"
cp work/Audit.lean "$project/"
diff -qr candidate/lean/Matmul4x4/Proofs "$project/Matmul4x4/Proofs"
cmp candidate/lean/Matmul4x4/LowerBound.lean "$project/Matmul4x4/LowerBound.lean"
cmp ../../lean_proj/Matmul4x4/Locked/Spec.lean "$project/Matmul4x4/Locked/Spec.lean"
cmp ../../lean_proj/Matmul4x4/Locked/CheckGate.lean "$project/Matmul4x4/Locked/CheckGate.lean"
cd "$project"
time lake build Matmul4x4
lake env lean Audit.lean
lake env lean Matmul4x4/Locked/CheckGate.lean
