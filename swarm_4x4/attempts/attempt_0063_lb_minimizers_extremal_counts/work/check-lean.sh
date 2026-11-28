#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
build="$(realpath work/proof)"
cache="$(realpath ../attempt_0051_lb_copy_charge_clean_directions/work/basis)"
cp -as --update=none "$cache/Matmul4x4/." "$build/Matmul4x4/"
for module in LowerBound UpperBound; do
  for extension in olean ilean; do
    file="$build/Matmul4x4/$module.$extension"
    if test -L "$file"; then rm "$file"; fi
  done
done
cp candidate/lean/Matmul4x4/LowerBound.lean "$build/Matmul4x4/LowerBound.lean"
cp candidate/lean/Matmul4x4/Proofs/FirstSpill.lean "$build/Matmul4x4/Proofs/FirstSpill.lean"
PYTHONDONTWRITEBYTECODE=1 ../../.venv/bin/python ../../scripts/ir_to_lean.py \
  candidate/best_4x4.ir "$build/Matmul4x4/UpperBound.lean"
export LEAN_PATH="$build"
lean=(lean +leanprover/lean4:v4.36.0 --root="$build")
"${lean[@]}" "$build/Matmul4x4/Proofs/FirstSpill.lean" -o "$build/Matmul4x4/Proofs/FirstSpill.olean"
"${lean[@]}" "$build/Matmul4x4/LowerBound.lean" -o "$build/Matmul4x4/LowerBound.olean"
"${lean[@]}" "$build/Matmul4x4/UpperBound.lean" -o "$build/Matmul4x4/UpperBound.olean"
"${lean[@]}" "$build/CheckGate.lean"
