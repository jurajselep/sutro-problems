#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
cache=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/replay-olean"
mkdir -p "$LEAN_PATH/Matmul4x4/"{Proofs,Locked}
for source in "$cache"/Matmul4x4/{Proofs,Locked}/*.olean; do
    case "${source##*/}" in
        DependencyPaths.olean|RankLossGates.olean|RankLossPivots.olean) continue ;;
    esac
    ln -sf "$source" "$LEAN_PATH/${source#"$cache"/}"
done
for module in DependencyPaths RankLossGates RankLossPivots EvictionCharge NestedPivotResidency NestedInputReserve NestedExitReserve; do
    path="Matmul4x4/Proofs/$module"
    lean --root=candidate/lean -o "$LEAN_PATH/$path.olean" "candidate/lean/$path.lean"
done
lean --root=candidate/lean -o "$LEAN_PATH/Matmul4x4/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean
lean work/Audit.lean
