#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=(../attempt_0196_*/work/replay)
export LEAN_PATH="$PWD/work/olean:$(realpath "${base[0]}")/.lake/build/lib/lean"
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$(realpath "${base[0]}")/.lake/build/lib/lean/Matmul4x4/." work/olean/Matmul4x4/
rm -f work/olean/Matmul4x4/Proofs/RankLossGates.olean work/olean/Matmul4x4/LowerBound.olean
src=candidate/lean/Matmul4x4
version=+leanprover/lean4:v4.36.0
for module in RankLossGates SquareCut; do
  lean "$version" --root=candidate/lean -o "work/olean/Matmul4x4/Proofs/$module.olean" "$src/Proofs/$module.lean"
done
lean "$version" work/Audit.lean
lean "$version" --root=candidate/lean -o work/olean/Matmul4x4/LowerBound.olean "$src/LowerBound.lean"
lean "$version" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
