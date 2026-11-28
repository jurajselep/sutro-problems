#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_PATH="$PWD/work/base-cache"
out="$LEAN_PATH/Matmul4x4/Proofs"
cd candidate/lean
for mod in CheapSuffixQuotient NestedBarrierReserve; do
  lean +leanprover/lean4:v4.36.0 -o "$out/$mod.olean" "Matmul4x4/Proofs/$mod.lean"
done
lean +leanprover/lean4:v4.36.0 -o "$out/../LowerBound.olean" Matmul4x4/LowerBound.lean
