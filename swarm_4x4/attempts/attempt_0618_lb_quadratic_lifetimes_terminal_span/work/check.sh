#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=$(realpath ../attempt_0602*/work/test)/.lake/build/lib/lean
export LEAN_PATH="$PWD/work/olean:$cache"
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$cache/Matmul4x4/." work/olean/Matmul4x4/
lean=(lean +leanprover/lean4:v4.36.0)
module_lower=Matmul4x4/LowerBound
module=Matmul4x4/Proofs/OccurrenceCut
"${lean[@]}" --root=candidate/lean -o "work/olean/$module.olean" "candidate/lean/$module.lean"
"${lean[@]}" work/Audit.lean
if [[ "${1:-}" == gate ]]; then
  [[ ! -L work/olean/$module_lower.olean ]] || unlink "work/olean/$module_lower.olean"
  "${lean[@]}" --root=candidate/lean -o "work/olean/$module_lower.olean" "candidate/lean/$module_lower.lean"
  "${lean[@]}" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
fi
