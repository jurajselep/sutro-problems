#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=$(realpath ../attempt_0196*/work/replay)/.lake/build/lib/lean
export LEAN_PATH="$PWD/work/olean:$cache"
lean=(lean +leanprover/lean4:v4.36.0)
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$cache/Matmul4x4/." work/olean/Matmul4x4/
rm -f work/olean/Matmul4x4/LowerBound.olean work/olean/Matmul4x4/Proofs/RankLossResult.olean
for name in RankLossPivots RankLossGates RankLossResult; do
  rank=Matmul4x4/Proofs/$name
  rm -f "work/olean/$rank.olean"
  "${lean[@]}" --root=candidate/lean -o "work/olean/$rank.olean" "candidate/lean/$rank.lean"
done
module=Matmul4x4/Proofs/ProjectedLifetime
"${lean[@]}" --root=candidate/lean -o "work/olean/$module.olean" "candidate/lean/$module.lean"
"${lean[@]}" --root=candidate/lean -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
"${lean[@]}" work/Audit.lean
"${lean[@]}" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
