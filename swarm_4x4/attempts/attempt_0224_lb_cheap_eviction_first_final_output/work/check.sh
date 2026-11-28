#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
cache=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$cache"
mkdir -p work/olean/Matmul4x4/Locked
for f in "$cache"/Matmul4x4/{Locked,Proofs}/*.olean; do
  case "${f##*/}" in DependencyPaths.olean|RankLossGates.olean) continue ;; esac
  ln -sf "$f" "work/olean/${f#"$cache"/}"
done
for module in DependencyPaths RankLossGates EvictionCharge NestedPivotResidency; do
  path="Matmul4x4/Proofs/$module"
  lean --root=candidate/lean -o "work/olean/$path.olean" "candidate/lean/$path.lean"
done
lean --root=candidate/lean -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
lean work/Audit.lean
