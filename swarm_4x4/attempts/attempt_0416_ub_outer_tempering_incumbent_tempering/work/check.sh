#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
root=$(realpath ../..)
ir=$(realpath "${1:-candidate/best_4x4.ir}")
"$root/.venv/bin/python" "$root/.locked_eval/evaluator.py" --mode ub --ir "$ir"
"$root/.venv/bin/python" "$root/scripts/ir_to_lean.py" "$ir" work/UpperBound.lean
printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >> work/UpperBound.lean
src=$(realpath work/UpperBound.lean)
cd "$root/lean_proj"
LEAN_PATH="$root/lean_proj/.lake/build/lib/lean" lean --root="$(dirname "$src")" "$src"
gate_cache=$(find "$root/attempts" -maxdepth 1 -name 'attempt_0196*' -print -quit)/work/replay/.lake/build/lib/lean
overlay="$(dirname "$src")/lean-overlay"
mkdir -p "$overlay/Matmul4x4"
for module in Locked Proofs LowerBound.olean; do
    ln -sfn "$gate_cache/Matmul4x4/$module" "$overlay/Matmul4x4/$module"
done
LEAN_PATH="$gate_cache" lean --root="$(dirname "$src")" -o "$overlay/Matmul4x4/UpperBound.olean" "$src"
gate="$root/lean_proj/Matmul4x4/Locked/CheckGate.lean"
LEAN_PATH="$overlay:$gate_cache" lean "$gate"
