#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
swarm="$(realpath ../..)"
scratch="$(realpath work)"
py="$swarm/.venv/bin/python"
project="$swarm/lean_proj"
(cd "$project" && LEAN_PATH="$project/.lake/build/lib/lean" lean "$scratch/ShearIdentity.lean")
for arg in "$@"; do
    ir="$(realpath "$arg")"
    proof="$scratch/Check_$(basename "$ir" .ir).lean"
    "$py" "$swarm/.locked_eval/evaluator.py" --mode ub --ir "$ir"
    "$py" "$swarm/scripts/ir_to_lean.py" "$ir" "$proof"
    printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >> "$proof"
    (cd "$project" && LEAN_PATH="$project/.lake/build/lib/lean" lean "$proof")
done
