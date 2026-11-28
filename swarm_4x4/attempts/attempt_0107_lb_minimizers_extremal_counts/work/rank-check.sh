#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$(realpath work/cached)"
for module in SuffixSeparator SuffixTrace DependencyPaths RankLossBoundary RankLossGates RankLossPivots RankLossResult; do
    lean -o "work/cached/Matmul4x4/Proofs/$module.olean" "work/rank-src/Matmul4x4/Proofs/$module.lean"
done
