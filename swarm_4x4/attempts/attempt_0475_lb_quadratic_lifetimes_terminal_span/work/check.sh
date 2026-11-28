#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=$(realpath ../attempt_0196*/work/replay)/.lake/build/lib/lean
out="$PWD/work/olean/Matmul4x4"
mkdir -p "$out/Proofs"
cp -as --update=none "$cache/Matmul4x4/." "$out/"
for module in Proofs/DeadlineQuotient LowerBound; do
  [[ ! -L "$out/$module.olean" ]] || unlink "$out/$module.olean"
done
export LEAN_PATH="$PWD/work/olean"
lean=(lean +leanprover/lean4:v4.36.0)
module=Proofs/DeadlineQuotient
"${lean[@]}" --root=candidate/lean -o "$out/$module.olean" "candidate/lean/Matmul4x4/$module.lean"
"${lean[@]}" work/Audit.lean
if [[ ${1:-} == gate ]]; then
  "${lean[@]}" --root=candidate/lean -o "$out/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean
  "${lean[@]}" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
fi
