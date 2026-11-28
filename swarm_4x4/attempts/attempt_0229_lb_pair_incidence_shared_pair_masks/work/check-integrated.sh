#!/bin/bash
set -eu
proofs=candidate/lean/Matmul4x4/Proofs
cache=work/olean/Matmul4x4/Proofs
if ! test -d work/olean; then
  base=(../attempt_0196*/work/replay/.lake/build/lib/lean)
  mkdir -p work/olean
  cp -as "$PWD/${base[0]}/." work/olean/
fi
for module in MajorLeafFailureWeights PhysicalMajorCuts PhysicalFrontierCuts; do
  if test -L "$cache/$module.olean"; then
    unlink "$cache/$module.olean"
  fi
  bash work/replay-lean.sh -o "$cache/$module.olean" "$proofs/$module.lean"
done
if test -L work/olean/Matmul4x4/LowerBound.olean; then
  unlink work/olean/Matmul4x4/LowerBound.olean
fi
bash work/replay-lean.sh -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
bash work/replay-lean.sh work/Audit.lean
