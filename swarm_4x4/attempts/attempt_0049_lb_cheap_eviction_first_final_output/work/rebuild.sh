#!/bin/bash
set -eu
for module in SpaceTime FourUse LoomisWhitney ExactProducts UntouchedRank DistinctOperandList FreshForms CheapScan CheapForms ResidentCut; do
  out="$PWD/work/cache/Matmul4x4/Proofs/$module.olean"
  if [ -L "$out" ]; then rm "$out"; fi
  bash work/check.sh -o "$out" "$PWD/candidate/lean/Matmul4x4/Proofs/$module.lean"
done
bash work/check.sh -o "$PWD/work/cache/Matmul4x4/LowerBound.olean" "$PWD/candidate/lean/Matmul4x4/LowerBound.lean"
cp ../../lean_proj/Matmul4x4/Locked/CheckGate.lean work/CheckGate.lean
ln -sf "$(realpath ../../lean_proj/.lake/build/lib/lean/Matmul4x4/UpperBound.olean)" work/cache/Matmul4x4/UpperBound.olean
bash work/check.sh "$PWD/work/CheckGate.lean"
