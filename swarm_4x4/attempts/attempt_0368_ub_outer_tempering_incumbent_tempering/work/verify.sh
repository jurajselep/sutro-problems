#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
root=$(realpath ../..)
ir=$(realpath "$1")
dest=$(realpath -m "work/check-$(basename "$ir" .ir)")
mkdir -p "$dest"
"$root/.venv/bin/python" "$root/.locked_eval/evaluator.py" --mode ub --ir "$ir"
"$root/.venv/bin/python" "$root/scripts/ir_to_lean.py" "$ir" "$dest/UpperBound.lean"
printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >> "$dest/UpperBound.lean"
(
    cd "$root/lean_proj"
    LEAN_PATH="$root/lean_proj/.lake/build/lib/lean" lean --root="$dest" "$dest/UpperBound.lean"
)
