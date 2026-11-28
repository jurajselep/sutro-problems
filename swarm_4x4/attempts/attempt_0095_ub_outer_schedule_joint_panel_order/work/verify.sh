#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
root=$(realpath ../..)
ir=$(realpath "$1")
out=$(realpath work)
"$root/.venv/bin/python" "$root/.locked_eval/evaluator.py" --mode ub --ir "$ir"
"$root/.venv/bin/python" "$root/scripts/ir_to_lean.py" "$ir" "$out/CheckUpper.lean"
printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >>"$out/CheckUpper.lean"
cd "$root/lean_proj"
LEAN_PATH="$root/lean_proj/.lake/build/lib/lean" lean "$out/CheckUpper.lean"
