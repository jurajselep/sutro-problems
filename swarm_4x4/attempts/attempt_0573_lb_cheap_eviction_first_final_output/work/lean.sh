#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
base=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$base"
for f in "$base"/Matmul4x4/{Proofs,Locked}/*.olean "$base"/Matmul4x4/{LowerBound,UpperBound}.olean; do
  path=${f#"$base/"}
  mkdir -p "work/olean/$(dirname "$path")"
  case "$path" in Matmul4x4/Proofs/RankLossGates.olean|Matmul4x4/Proofs/RankLossBoundary.olean|Matmul4x4/LowerBound.olean) continue ;; esac
  if [[ ! -e "work/olean/$path" ]]; then ln -s "$f" "work/olean/$path"; fi
done
exec lean --root=candidate/lean "$@"
