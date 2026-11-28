#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
base=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/cache:$base"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
for f in "$base"/Matmul4x4/{Proofs,Locked}/*.olean "$base"/Matmul4x4/UpperBound.olean; do
    name=${f#"$base/"}
    mkdir -p "work/cache/$(dirname "$name")"
    if [[ ! -e "work/cache/$name" ]]; then ln -s "$f" "work/cache/$name"; fi
done
for m in DependencyPaths RankLossGates EvictionCharge NestedPivotResidency SuffixReadSignatures ReentryEscrow PivotSignatureJoin; do
    rm -f "work/cache/Matmul4x4/Proofs/$m.olean"
    lean --root=work/join -o "work/cache/Matmul4x4/Proofs/$m.olean" "work/join/Matmul4x4/Proofs/$m.lean"
done
