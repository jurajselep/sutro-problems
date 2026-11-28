#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
swarm="$(realpath ../..)"
scratch="$(realpath work)"
py="$swarm/.venv/bin/python"
"$py" work/replay.py work/late_anchor.order 13 --output work/replayed.ir
cmp work/replayed.ir candidate/best_4x4.ir
"$py" "$swarm/.locked_eval/evaluator.py" --mode ub --ir "$(realpath candidate/best_4x4.ir)"
"$py" "$swarm/scripts/ir_to_lean.py" candidate/best_4x4.ir work/CheckUpper.lean
printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >> work/CheckUpper.lean
cd "$swarm/lean_proj"
LEAN_PATH="$swarm/lean_proj/.lake/build/lib/lean" lean "$scratch/CheckUpper.lean"
