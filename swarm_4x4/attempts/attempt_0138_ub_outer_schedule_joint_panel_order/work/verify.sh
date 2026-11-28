#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
swarm=$(realpath ../..)
for ir in "$@"; do
    ir=$(realpath "$ir")
    "$swarm/.venv/bin/python" "$swarm/.locked_eval/evaluator.py" --mode ub --ir "$ir"
    proof="$(realpath work)/$(basename "$ir" .ir).lean"
    "$swarm/.venv/bin/python" "$swarm/scripts/ir_to_lean.py" "$ir" "$proof"
    printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >> "$proof"
    (cd "$swarm/lean_proj" && LEAN_PATH="$swarm/lean_proj/.lake/build/lib/lean" lean "$proof")
done
