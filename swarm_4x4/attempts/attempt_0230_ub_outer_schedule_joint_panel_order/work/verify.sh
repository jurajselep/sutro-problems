#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
swarm="$(realpath ../..)"
scratch="$(realpath work)"
py="$swarm/.venv/bin/python"
"$py" work/verify.py "$1" work/verified.ir
"$py" "$swarm/.locked_eval/evaluator.py" --mode ub --ir "$scratch/verified.ir"
"$py" "$swarm/scripts/ir_to_lean.py" work/verified.ir work/CheckUpper.lean
printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >> work/CheckUpper.lean
cd "$swarm/lean_proj"
LEAN_PATH="$swarm/lean_proj/.lake/build/lib/lean" lean "$scratch/CheckUpper.lean"
