#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
cache=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$cache"
mkdir -p work/olean/Matmul4x4/{Proofs,Locked}
for file in "$cache"/Matmul4x4/{Proofs,Locked}/*.olean; do
    case "${file##*/}" in DependencyPaths.olean|RankLossGates.olean|RankLossPivots.olean) continue ;; esac
    ln -sfn "$file" "work/olean/${file#"$cache"/}"
done
for module in DependencyPaths RankLossGates RankLossPivots EvictionCharge NestedPivotResidency NestedInputReserve NestedExitReserve SquareCut RankLossJoin; do
    path="Matmul4x4/Proofs/$module"
    lean --root=candidate/lean -o "work/olean/$path.olean" "candidate/lean/$path.lean"
done
