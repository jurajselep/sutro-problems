#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source work/cache.env
cache=${LEAN_PATH#*:}
local_cache=${LEAN_PATH%%:*}
mkdir -p "$local_cache"/Matmul4x4/{Locked,Proofs}
for f in "$cache"/Matmul4x4/{Locked,Proofs}/*.olean; do
    case "${f##*/}" in
        DependencyPaths.olean|RankLossPivots.olean|RankLossResult.olean|NestedRankResidency.olean) ;;
        *) ln -sf "$f" "$local_cache/${f#"$cache"/}" ;;
    esac
done
for module in DependencyPaths RankLossPivots RankLossResult NestedRankResidency; do
    file="Matmul4x4/Proofs/$module"
    lean -o "$local_cache/$file.olean" "candidate/lean/$file.lean"
done
lean -o "$local_cache/Matmul4x4/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean
lean work/Audit.lean
