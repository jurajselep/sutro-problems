#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
cache=$(realpath ../attempt_0056_lb_operand_pairs_four_cell_pairs/work/olean)
cp -as --update=none "$cache/Matmul4x4/." work/check/Matmul4x4/
for module in LowerBound UpperBound Locked/CheckGate Proofs/FirstSpill Proofs/LoomisWhitney Proofs/ResidentCut; do
  for ext in olean olean.private olean.server ilean; do
    file="work/check/Matmul4x4/$module.$ext"
    if test -L "$file"; then rm "$file"; fi
  done
done
export LEAN_PATH="$PWD/work/check"
lean=(lean +leanprover/lean4:v4.36.0)
for mod in LoomisWhitney ResidentCut; do
  "${lean[@]}" --root=candidate/lean -o "work/check/Matmul4x4/Proofs/$mod.olean" "candidate/lean/Matmul4x4/Proofs/$mod.lean"
done
"${lean[@]}" --root=candidate/lean -o work/check/Matmul4x4/Proofs/FirstSpill.olean candidate/lean/Matmul4x4/Proofs/FirstSpill.lean
"${lean[@]}" --root=candidate/lean -o work/check/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
PYTHONDONTWRITEBYTECODE=1 ../../.venv/bin/python ../../scripts/ir_to_lean.py candidate/best_4x4.ir work/check/Matmul4x4/UpperBound.lean
"${lean[@]}" --root=work/check -o work/check/Matmul4x4/UpperBound.olean work/check/Matmul4x4/UpperBound.lean
"${lean[@]}" --root=../../lean_proj -o work/check/Matmul4x4/Locked/CheckGate.olean ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
"${lean[@]}" work/Audit.lean
