#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
cache=(../attempt_0100_*/work/clean-project/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$(realpath "${cache[0]}")"
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$(realpath "${cache[0]}")"/Matmul4x4/. work/olean/Matmul4x4/
rm -f work/olean/Matmul4x4/Proofs/{DependencyPaths,RankLossGates,RankLossPivots,RankLossResult}.olean work/olean/Matmul4x4/LowerBound.olean
for mod in DependencyPaths RankLossGates RankLossPivots RankLossResult; do
  lean +leanprover/lean4:v4.36.0 --root=candidate/lean \
    -o "work/olean/Matmul4x4/Proofs/$mod.olean" \
    "candidate/lean/Matmul4x4/Proofs/$mod.lean"
done
lean +leanprover/lean4:v4.36.0 work/Audit.lean
lean +leanprover/lean4:v4.36.0 --root=candidate/lean \
  -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
locked=(../attempt_0100_*/work/clean-project/Matmul4x4/Locked/CheckGate.lean)
lean +leanprover/lean4:v4.36.0 "${locked[0]}"
