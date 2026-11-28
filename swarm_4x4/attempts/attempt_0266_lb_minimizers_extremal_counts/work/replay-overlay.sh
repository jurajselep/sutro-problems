#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_PATH="$PWD/work/overlay-obj"
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
src=work/replay-join/Matmul4x4
for mod in Proofs/DependencyPaths Proofs/RankLossResult Proofs/ParityComponentBudget \
           Proofs/SaturatedRankLossJoin Proofs/SharedProductJoin LowerBound Locked/CheckGate; do
    out="work/overlay-obj/Matmul4x4/$mod.olean"
    if [[ -L "$out" ]]; then unlink "$out"; fi
    "$lean" -o "$out" "$src/$mod.lean"
done
"$lean" work/bridge/Audit.lean
