#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
cache="$(realpath ../attempt_0070_lb_minimizers_extremal_counts/work/check)"
mkdir -p work/olean/Matmul4x4
cp -as --update=none "$cache/Matmul4x4/." work/olean/Matmul4x4/
export LEAN_PATH="$PWD/work/olean"
lean=(lean +leanprover/lean4:v4.36.0)
"${lean[@]}" --root=candidate/lean -o work/olean/Matmul4x4/Proofs/TerminalProducts.olean candidate/lean/Matmul4x4/Proofs/TerminalProducts.lean
"${lean[@]}" work/AuditTerminal.lean
"${lean[@]}" --root=candidate/lean candidate/lean/Matmul4x4/LowerBound.lean
