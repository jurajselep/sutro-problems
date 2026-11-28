#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=$(realpath ../attempt_0196*/work/replay)/.lake/build/lib/lean
out="$PWD/work/olean/Matmul4x4"
mkdir -p "$out/Proofs"
cp -as --update=none "$cache/Matmul4x4/." "$out/"
export LEAN_PATH="$PWD/work/olean"
lean=(lean +leanprover/lean4:v4.36.0)
"${lean[@]}" --root=candidate/lean -o "$out/Proofs/StaggeredCut.olean" candidate/lean/Matmul4x4/Proofs/StaggeredCut.lean
"${lean[@]}" work/Audit.lean
if [[ ${1:-} == gate ]]; then
  [[ ! -L "$out/LowerBound.olean" ]] || unlink "$out/LowerBound.olean"
  "${lean[@]}" --root=candidate/lean -o "$out/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean
  "${lean[@]}" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
fi
"${lean[@]}" --root=work -o work/olean/FixtureData.olean work/FixtureData.lean
"${lean[@]}" --root=work work/Fixture.lean
