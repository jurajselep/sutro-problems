#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
base=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$base"
mkdir -p work/olean/Matmul4x4/Proofs
for file in "$base"/Matmul4x4/{Proofs,Locked}/*.olean "$base"/Matmul4x4/{LowerBound,UpperBound}.olean; do
  rel=${file#"$base/"}
  case "$rel" in Matmul4x4/Proofs/RankLossGates.olean|Matmul4x4/Proofs/RankLossBoundary.olean|Matmul4x4/LowerBound.olean) continue ;; esac
  mkdir -p "work/olean/$(dirname "$rel")"
  if [[ ! -e "work/olean/$rel" ]]; then ln -s "$file" "work/olean/$rel"; fi
done
for mod in RankLossGates RankLossBoundary PivotTailRank; do
  lean --root=candidate/lean -o "work/olean/Matmul4x4/Proofs/$mod.olean" "candidate/lean/Matmul4x4/Proofs/$mod.lean"
done
lean --root=candidate/lean -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
lean work/Audit.lean
lean ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
