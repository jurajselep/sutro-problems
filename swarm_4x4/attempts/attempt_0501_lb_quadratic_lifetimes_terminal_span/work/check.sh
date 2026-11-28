#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=$(realpath ../attempt_0196*/work/replay)/.lake/build/lib/lean
export LEAN_PATH="$PWD/work/olean:$cache"
lean=(lean +leanprover/lean4:v4.36.0)
mod=Matmul4x4/Proofs/LifetimeCorridor
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$cache/Matmul4x4/." work/olean/Matmul4x4/
"${lean[@]}" --root=candidate/lean -o "work/olean/$mod.olean" "candidate/lean/$mod.lean"
if [[ "${1:-}" == gate ]]; then
  rm -f work/olean/Matmul4x4/LowerBound.olean
  "${lean[@]}" --root=candidate/lean -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
  "${lean[@]}" work/Audit.lean
  "${lean[@]}" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
fi
