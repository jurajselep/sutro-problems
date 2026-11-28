#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0504_*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/obj:$base"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
first=(Cap448FamilyProgram Cap448FamilyGraph Cap448Physical RankLossGates RankLossResult PivotObservation LifetimeCorridor KernelSupportBranch ShortCycleProjection)
for f in "$base"/Matmul4x4/{Proofs,Locked}/*.olean "$base"/Matmul4x4/UpperBound.olean; do
    rel=${f#"$base/"}
    mkdir -p "work/obj/$(dirname "$rel")"
    if [[ ! -e "work/obj/$rel" ]]; then ln -s "$f" "work/obj/$rel"; fi
done
for m in "${first[@]}"; do
    out="work/obj/Matmul4x4/Proofs/$m.olean"
    if [[ -L "$out" ]]; then unlink "$out"; fi
    lean --root=candidate/lean -o "$out" "candidate/lean/Matmul4x4/Proofs/$m.lean"
done
lean --root=candidate/lean -o work/obj/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
lean --root=../../lean_proj ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
