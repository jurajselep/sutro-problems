#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=(../attempt_0196_*/work/replay)
export LEAN_PATH="$PWD/work/olean:$(realpath "${base[0]}")/.lake/build/lib/lean"
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$(realpath "${base[0]}")/.lake/build/lib/lean/Matmul4x4/." work/olean/Matmul4x4/
lean_cmd=(lean +leanprover/lean4:v4.36.0)
"${lean_cmd[@]}" --root=candidate/lean -o work/olean/Matmul4x4/Proofs/PairedProducerCut.olean candidate/lean/Matmul4x4/Proofs/PairedProducerCut.lean
if [[ "${1:-}" == gate ]]; then
  "${lean_cmd[@]}" work/Audit.lean
  [[ ! -L work/olean/Matmul4x4/LowerBound.olean ]] || rm work/olean/Matmul4x4/LowerBound.olean
  "${lean_cmd[@]}" --root=candidate/lean -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
  "${lean_cmd[@]}" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
fi
