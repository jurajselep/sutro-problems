#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0196*/work/replay)/.lake/build/lib/lean
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$base/Matmul4x4/." work/olean/Matmul4x4/
for file in LowerBound Proofs/UnopenedMatching; do
    if [[ -L "work/olean/Matmul4x4/$file.olean" ]]; then unlink "work/olean/Matmul4x4/$file.olean"; fi
done
export LEAN_PATH="$PWD/work/olean:$base"
lean=(lean +leanprover/lean4:v4.36.0)
module=Matmul4x4/Proofs/UnopenedMatching
"${lean[@]}" --root=candidate/lean -o "work/olean/$module.olean" "candidate/lean/$module.lean"
if [[ "${1:-}" == gate ]]; then
    "${lean[@]}" work/Audit.lean
    "${lean[@]}" --root=candidate/lean -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
    "${lean[@]}" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
fi
