#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0504_*/work/replay/.lake/build/lib/lean)
extra="$PWD/work/cached"
mkdir -p "$extra/Matmul4x4/Proofs"
cp -as --update=none "$base/." "$extra/"
for entry in 0512:JointOperandWindows 0513:FiniteEventResidency 0514:PhysicalBranchTotals 0514:AllLeafFailures 0514:SharedImageComponents 0515:ResidualDual; do
  f=$(realpath ../attempt_${entry%:*}_*/work/olean/Matmul4x4/Proofs/${entry#*:}.olean)
  ln -sfn "$f" "$extra/Matmul4x4/Proofs/${entry#*:}.olean"
done
export LEAN_PATH="$extra"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
for module in DependencyPaths RankLossGates RankLossPivots RankLossResult QuadraticEvaluation UnopenedMatching OneFiberSpan CutMatching Cap448FamilyProgram Cap448FamilyGraph Cap448Physical; do
  out="$extra/Matmul4x4/Proofs/$module.olean"
  if [[ -L "$out" ]]; then unlink "$out"; fi
  lean --root=candidate/lean -o "$out" "candidate/lean/Matmul4x4/Proofs/$module.lean"
done
lean --root=candidate/lean -o "$extra/Matmul4x4/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean
