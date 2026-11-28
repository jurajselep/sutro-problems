#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
swarm="$(realpath ../..)"
scratch="$(realpath work)"
py="$swarm/.venv/bin/python"
ir="$(realpath "${1:-candidate/best_4x4.ir}")"
"$py" "$swarm/.locked_eval/evaluator.py" --mode ub --ir "$ir"
"$py" "$swarm/scripts/ir_to_lean.py" "$ir" "$scratch/CheckUpper.lean"
printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >> "$scratch/CheckUpper.lean"
cd "$swarm/lean_proj"
LEAN_PATH="$PWD/.lake/build/lib/lean" lean "$scratch/CheckUpper.lean"
