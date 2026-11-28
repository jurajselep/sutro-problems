#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
root=$(realpath ../..)
ir=$(realpath "$1")
label=$(basename "$ir" .ir)
scratch="$(realpath work)/lean-$label"
mkdir -p "$scratch/Matmul4x4"
cache=$(find "$root/attempts" -maxdepth 1 -name 'attempt_0196*' -print -quit)/work/replay/.lake/build/lib/lean
for module in Locked Proofs LowerBound.olean; do
    ln -sfn "$cache/Matmul4x4/$module" "$scratch/Matmul4x4/$module"
done
"$root/.venv/bin/python" "$root/.locked_eval/evaluator.py" --mode ub --ir "$ir"
"$root/.venv/bin/python" "$root/scripts/ir_to_lean.py" "$ir" "$scratch/UpperBound.lean"
printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >> "$scratch/UpperBound.lean"
cd "$root/lean_proj"
LEAN_PATH="$cache" lean --root="$scratch" -o "$scratch/Matmul4x4/UpperBound.olean" "$scratch/UpperBound.lean"
LEAN_PATH="$scratch:$cache" lean Matmul4x4/Locked/CheckGate.lean
