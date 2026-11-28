#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
swarm="$(realpath ../..)"
scratch="$(realpath work)"
ir="$(realpath "$1")"
proof="$scratch/Check_$(basename "$ir" .ir).lean"
py="$swarm/.venv/bin/python"
"$py" "$swarm/.locked_eval/evaluator.py" --mode ub --ir "$ir"
"$py" "$swarm/scripts/ir_to_lean.py" "$ir" "$proof"
printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >> "$proof"
cd "$swarm/lean_proj"
LEAN_PATH="$PWD/.lake/build/lib/lean" lean "$proof"
