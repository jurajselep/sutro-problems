#!/usr/bin/env bash
set -e
export PYTHONDONTWRITEBYTECODE=1
root=$(realpath ../..)
"$root/.venv/bin/python" "$root/.locked_eval/evaluator.py" --mode ub --ir "$1"
"$root/.venv/bin/python" "$root/scripts/ir_to_lean.py" "$1" work/UpperBound.lean
cp work/UpperBound.lean work/CheckUpper.lean
printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >>work/CheckUpper.lean
cd "$root/lean_proj"
LEAN_PATH="$root/lean_proj/.lake/build/lib/lean" lean "$OLDPWD/work/CheckUpper.lean"
