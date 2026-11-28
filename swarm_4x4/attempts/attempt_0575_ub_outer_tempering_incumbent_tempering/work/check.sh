#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
attempt_dir=$(pwd)
swarm_dir=$(realpath ../..)
ir=$(realpath "$1")
label=$(basename "$ir" .ir)
cache="$(find "$(realpath ..)" -maxdepth 1 -name 'attempt_0196*' -print -quit)/work/replay/.lake/build/lib/lean"
scratch="$attempt_dir/work/lean-$label"
mkdir -p "$scratch/Matmul4x4"
src="$scratch/UpperBound.lean"
for module in Locked Proofs LowerBound.olean; do
    ln -sfn "$cache/Matmul4x4/$module" "$scratch/Matmul4x4/$module"
done

"$swarm_dir/.venv/bin/python" "$swarm_dir/.locked_eval/evaluator.py" --mode ub --ir "$ir"
"$swarm_dir/.venv/bin/python" "$swarm_dir/scripts/ir_to_lean.py" "$ir" "$src"
printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >> "$src"
cd "$swarm_dir/lean_proj"
LEAN_PATH="$cache" lean --root="$scratch" -o "$scratch/Matmul4x4/UpperBound.olean" "$src"
LEAN_PATH="$scratch:$cache" lean Matmul4x4/Locked/CheckGate.lean
