#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
cache="$(realpath ../attempt_0073_lb_operand_pairs_four_cell_pairs/work/check)"
mkdir -p work/lean-cache/Matmul4x4
cp -as --update=none "$cache/Matmul4x4/." work/lean-cache/Matmul4x4/
export LEAN_PATH="$PWD/work/lean-cache"
lean=(lean +leanprover/lean4:v4.36.0)
cache="$LEAN_PATH/Matmul4x4/Proofs"
src=candidate/lean/Matmul4x4/Proofs
rm -f "$cache/FourUse.olean"
"${lean[@]}" --root=candidate/lean -o "$cache/FourUse.olean" "$src/FourUse.lean"
"${lean[@]}" --root=candidate/lean -o "$cache/SuffixQuotient.olean" "$src/SuffixQuotient.lean"
"${lean[@]}" work/AuditSuffix.lean
"${lean[@]}" --root=candidate/lean candidate/lean/Matmul4x4/LowerBound.lean
