#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cp -r candidate/lean/Matmul4x4/. work/replay/Matmul4x4/
PYTHONDONTWRITEBYTECODE=1 python3 ../../scripts/ir_to_lean.py candidate/best_4x4.ir work/replay/Matmul4x4/UpperBound.lean
cmp ../../lean_proj/Matmul4x4/Locked/Spec.lean work/replay/Matmul4x4/Locked/Spec.lean
cmp ../../lean_proj/Matmul4x4/Locked/CheckGate.lean work/replay/Matmul4x4/Locked/CheckGate.lean
diff -qr candidate/lean/Matmul4x4/Proofs work/replay/Matmul4x4/Proofs
cd work/replay
lake build Matmul4x4
lake env lean ../Audit.lean
