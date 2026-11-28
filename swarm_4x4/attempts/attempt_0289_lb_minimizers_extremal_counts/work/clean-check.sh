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
lake build Matmul4x4
cat > Audit.lean <<'LEAN'
import Matmul4x4.Proofs.ExactQuotientJoin
#print axioms Matmul4x4.Proofs.ExactQuotientJoin.shared_expansion
#print axioms Matmul4x4.Proofs.ExactQuotientJoin.outside_distinguishes
LEAN
lake env lean Audit.lean
