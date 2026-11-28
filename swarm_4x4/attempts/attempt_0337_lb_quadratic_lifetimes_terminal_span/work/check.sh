#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=(../attempt_0196_*/work/replay)
export LEAN_PATH="$PWD/work/olean"
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$(realpath "${base[0]}")/.lake/build/lib/lean/Matmul4x4/." work/olean/Matmul4x4/
if [[ -L work/olean/Matmul4x4/LowerBound.olean ]]; then rm work/olean/Matmul4x4/LowerBound.olean; fi
lean4=(lean +leanprover/lean4:v4.36.0)
"${lean4[@]}" --root=candidate/lean -o work/olean/Matmul4x4/Proofs/NestedResidency.olean \
  candidate/lean/Matmul4x4/Proofs/NestedResidency.lean
"${lean4[@]}" --root=candidate/lean -o work/olean/Matmul4x4/LowerBound.olean \
  candidate/lean/Matmul4x4/LowerBound.lean
"${lean4[@]}" work/Fixture.lean
"${lean4[@]}" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
