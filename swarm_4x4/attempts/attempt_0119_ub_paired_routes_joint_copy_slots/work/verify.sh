#!/usr/bin/env bash
set -euo pipefail
attempt=$(cd "$(dirname "$0")/.." && pwd)
swarm=$(cd "$attempt/../.." && pwd)
ir=${1:-"$attempt/candidate/best_4x4.ir"}
ir=$(realpath "$ir")
export PYTHONDONTWRITEBYTECODE=1
"$swarm/.venv/bin/python" "$swarm/.locked_eval/evaluator.py" --mode ub --ir "$ir"
lean_source="$attempt/work/UpperBound.lean"
"$swarm/.venv/bin/python" "$swarm/scripts/ir_to_lean.py" "$ir" "$lean_source"
printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >> "$lean_source"
cd "$swarm/lean_proj"
LEAN_PATH="$PWD/.lake/build/lib/lean" lean "$lean_source"
