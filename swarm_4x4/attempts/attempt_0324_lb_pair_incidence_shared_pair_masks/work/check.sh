#!/usr/bin/env bash
set -eu
base=(../attempt_0196*/work/replay/.lake/build/lib/lean)
mkdir -p work/olean
cp -as --update=none "$PWD/${base[0]}/." work/olean/
export LEAN_PATH="$PWD/work/olean"
leanbin=(lean +leanprover/lean4:v4.36.0)
for module in MajorLeafFailureWeights RankMajorLeafCuts; do
  target="work/olean/Matmul4x4/Proofs/$module.olean"
  if test -L "$target"; then unlink "$target"; fi
  "${leanbin[@]}" -o "$target" "candidate/lean/Matmul4x4/Proofs/$module.lean"
done
target="work/olean/Matmul4x4/LowerBound.olean"
if test -L "$target"; then unlink "$target"; fi
"${leanbin[@]}" -o "$target" candidate/lean/Matmul4x4/LowerBound.lean
"${leanbin[@]}" work/Audit.lean
