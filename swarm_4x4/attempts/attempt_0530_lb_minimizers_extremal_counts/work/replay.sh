#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
project="$PWD/work/${1:-replay}"
mkdir -p "$project/Matmul4x4/Locked"
cp ../../lean_proj/{lakefile.toml,lake-manifest.json,lean-toolchain,Matmul4x4.lean} "$project/"
cp -n ../../lean_proj/Matmul4x4/Locked/{Spec,CheckGate}.lean "$project/Matmul4x4/Locked/"
cmp "$project/Matmul4x4/Locked/Spec.lean" ../../lean_proj/Matmul4x4/Locked/Spec.lean
cmp "$project/Matmul4x4/Locked/CheckGate.lean" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
PYTHONDONTWRITEBYTECODE=1 ../../.venv/bin/python ../../scripts/ir_to_lean.py candidate/best_4x4.ir "$project/Matmul4x4/UpperBound.lean"
cp -a candidate/lean/Matmul4x4/{Proofs,LowerBound.lean} "$project/Matmul4x4/"
cd "$project"
env -u LEAN_PATH -u LEAN_SRC_PATH lake build Matmul4x4
