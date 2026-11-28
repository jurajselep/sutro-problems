#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=(../attempt_0196_*/work/replay)
cache="$(realpath "${base[0]}")/.lake/build/lib/lean"
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$cache/Matmul4x4/." work/olean/Matmul4x4/
rm -f work/olean/Matmul4x4/LowerBound.olean
export LEAN_PATH="$PWD/work/olean"
lean=(lean +leanprover/lean4:v4.36.0)
for module in Proofs/PrimeQuadraticCut Proofs/TorsionChannels LowerBound; do
  "${lean[@]}" --root=candidate/lean -o "work/olean/Matmul4x4/$module.olean" \
    "candidate/lean/Matmul4x4/$module.lean"
done
python3 -B work/make_lean_fixture.py
"${lean[@]}" work/TorsionFixture.lean
"${lean[@]}" work/TwoTorsionFixture.lean
"${lean[@]}" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
