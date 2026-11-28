#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
root=$(realpath ../..)
ir=$(realpath "$1")
cache=$(realpath ../attempt_0617_*/work/olean)
out=$(realpath work)/lean-check
mkdir -p "$out/Matmul4x4"
for module in Locked Proofs LowerBound.olean; do
  ln -sfn "$cache/Matmul4x4/$module" "$out/Matmul4x4/$module"
done
"$root/.venv/bin/python" "$root/scripts/ir_to_lean.py" "$ir" "$out/UpperBound.lean"
(
  cd "$root/lean_proj"
  LEAN_PATH="$cache" lean --root="$out" -o "$out/Matmul4x4/UpperBound.olean" "$out/UpperBound.lean"
  LEAN_PATH="$out:$cache" lean "$root/lean_proj/Matmul4x4/Locked/CheckGate.lean"
)
