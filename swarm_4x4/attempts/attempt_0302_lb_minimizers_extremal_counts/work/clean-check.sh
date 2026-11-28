#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root=$(realpath ../..)
project=$(mktemp -d "$PWD/work/clean.XXXXXX")
printf '%s\n' "$project" > work/clean.path
cp "$root"/lean_proj/{lakefile.toml,lean-toolchain,lake-manifest.json,Matmul4x4.lean} "$project/"
cp -r candidate/lean/Matmul4x4 "$project/"
mkdir -p "$project/Matmul4x4/Locked"
cp "$root"/lean_proj/Matmul4x4/Locked/{Spec,CheckGate}.lean "$project/Matmul4x4/Locked/"
PYTHONDONTWRITEBYTECODE=1 "$root/.venv/bin/python" "$root/scripts/ir_to_lean.py" candidate/best_4x4.ir "$project/Matmul4x4/UpperBound.lean"
cd "$project"
time lake build Matmul4x4
cat > Audit.lean <<'LEAN'
import Matmul4x4.Proofs.RankLossJoin
#print axioms Matmul4x4.Proofs.RankLossJoin.tight_cut
#print axioms Matmul4x4.Proofs.NestedInputReserve.tight_nested_input_cut
LEAN
lake env lean Audit.lean
