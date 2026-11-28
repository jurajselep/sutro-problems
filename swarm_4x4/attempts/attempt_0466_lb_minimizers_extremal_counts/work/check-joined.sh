#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export LEAN_PATH="$PWD/work/cache"
for module in OrderedResidency OperandWindows FinalizedOperandWindows; do
  lean --root=candidate/lean -o "work/cache/Matmul4x4/Proofs/$module.olean" "candidate/lean/Matmul4x4/Proofs/$module.lean"
done
