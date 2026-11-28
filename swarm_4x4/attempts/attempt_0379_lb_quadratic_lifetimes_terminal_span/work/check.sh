#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=(../attempt_0196_*/work/replay)
export LEAN_PATH="$PWD/work/olean"
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$(realpath "${base[0]}")/.lake/build/lib/lean/Matmul4x4/." work/olean/Matmul4x4/
lean_cmd=(lean +leanprover/lean4:v4.36.0)
rm -f work/olean/Matmul4x4/LowerBound.olean
"${lean_cmd[@]}" --root=candidate/lean -o work/olean/Matmul4x4/Proofs/RelayElimination.olean candidate/lean/Matmul4x4/Proofs/RelayElimination.lean
"${lean_cmd[@]}" --root=candidate/lean -o work/olean/Matmul4x4/Proofs/CoefficientOrigins.olean candidate/lean/Matmul4x4/Proofs/CoefficientOrigins.lean
if [[ "${1:-}" == gate ]]; then
  "${lean_cmd[@]}" --root=candidate/lean -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
  "${lean_cmd[@]}" work/Audit.lean
  "${lean_cmd[@]}" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
fi
