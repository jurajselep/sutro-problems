#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")/.."
root=$(realpath ../..)
project=$(mktemp -d "$PWD/work/clean.XXXXXX")
printf '%s\n' "$project" > work/clean.path
cp "$root"/lean_proj/{lakefile.toml,lean-toolchain,lake-manifest.json,Matmul4x4.lean} "$project/"
cp -r candidate/lean/Matmul4x4 "$project/"
cp -r work/overlay/Matmul4x4/Proofs/. "$project/Matmul4x4/Proofs/"
mkdir -p "$project/Matmul4x4/Locked"
cp "$root"/lean_proj/Matmul4x4/Locked/{Spec,CheckGate}.lean "$project/Matmul4x4/Locked/"
"$root/.venv/bin/python" "$root/scripts/ir_to_lean.py" candidate/best_4x4.ir "$project/Matmul4x4/UpperBound.lean"
sed -i '1i import Matmul4x4.Proofs.RankedWindowBudget' "$project/Matmul4x4/LowerBound.lean"
cat > "$project/Audit.lean" <<'LEAN'
import Matmul4x4.Proofs.RankedWindowBudget

#print axioms Matmul4x4.Proofs.ResidentCut.full_tier_has_high_read
#print axioms Matmul4x4.Proofs.RankedWindowBudget.full_tier_window_budget
#print axioms Matmul4x4.Proofs.RankedWindowBudget.full_tier_saturated_budget
#print axioms Matmul4x4.Proofs.RankedWindowBudget.tight_graph_window_budget
#print axioms Matmul4x4.Proofs.RankedWindowBudget.tight_graph_tier_budget
#print axioms Matmul4x4.Proofs.RankedWindowBudget.tight_graph_nested_spills
LEAN
cd "$project"
time lake build Matmul4x4
lake env lean Audit.lean
