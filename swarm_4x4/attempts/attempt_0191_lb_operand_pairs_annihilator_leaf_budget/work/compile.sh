#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
export LEAN_PATH="$(realpath work/lib)"
lean +leanprover/lean4:v4.36.0 --root=candidate/lean -j1 -o work/lib/Matmul4x4/Proofs/AnnihilatorLeafBudget.olean candidate/lean/Matmul4x4/Proofs/AnnihilatorLeafBudget.lean
