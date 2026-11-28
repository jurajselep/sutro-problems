#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p work/replay/Matmul4x4
cp ../../lean_proj/{lakefile.toml,lake-manifest.json,lean-toolchain,Matmul4x4.lean} work/replay/
if [[ ! -d work/replay/Matmul4x4/Locked ]]; then
  cp -r ../../lean_proj/Matmul4x4/Locked work/replay/Matmul4x4/
fi
for file in Spec.lean CheckGate.lean; do
  cmp "../../lean_proj/Matmul4x4/Locked/$file" "work/replay/Matmul4x4/Locked/$file"
done
cp -r candidate/lean/Matmul4x4/. work/replay/Matmul4x4/
cp -r work/join/Matmul4x4/. work/replay/Matmul4x4/
PYTHONDONTWRITEBYTECODE=1 python3 ../../scripts/ir_to_lean.py candidate/best_4x4.ir work/replay/Matmul4x4/UpperBound.lean
cd work/replay
lake build Matmul4x4
lake env lean Matmul4x4/Locked/CheckGate.lean
lake env lean ../Audit.lean
