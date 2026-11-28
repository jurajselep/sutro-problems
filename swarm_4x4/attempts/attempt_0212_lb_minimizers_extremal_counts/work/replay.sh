#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
project=$(mktemp -d "$PWD/work/replay.XXXXXX")
swarm=../..
mkdir -p "$project/Matmul4x4/Locked"
cp "$swarm"/lean_proj/{lakefile.toml,lake-manifest.json,lean-toolchain,Matmul4x4.lean} "$project/"
cp "$swarm"/lean_proj/Matmul4x4/Locked/{Spec.lean,CheckGate.lean} "$project/Matmul4x4/Locked/"
cp -a candidate/lean/Matmul4x4/. "$project/Matmul4x4/"
PYTHONDONTWRITEBYTECODE=1 python3 "$swarm/scripts/ir_to_lean.py" candidate/best_4x4.ir "$project/Matmul4x4/UpperBound.lean"
(
  cd "$project"
  sha256sum Matmul4x4/Locked/*.lean
  time lake build Matmul4x4
)
