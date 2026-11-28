#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_PATH="$PWD/work/base-cache:$(realpath ../attempt_0354_*/work/clean.*/.lake/build/lib/lean)"
out="$PWD/work/base-cache/Matmul4x4/Proofs"
cd candidate/lean
for mod in DependencyPaths RankLossGates RankLossPivots EvictionCharge NestedKernel NestedPivotResidency NestedPrefixReserve CheapSuffixQuotient NestedBarrierReserve; do
  lean +leanprover/lean4:v4.36.0 -o "$out/$mod.olean" "Matmul4x4/Proofs/$mod.lean"
done
lean +leanprover/lean4:v4.36.0 -o "$out/../LowerBound.olean" Matmul4x4/LowerBound.lean
