#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0196*/work/replay)/.lake/build/lib/lean
out="$PWD/work/olean"
mkdir -p "$out/Matmul4x4/Proofs"
cp -as --update=none "$base/Matmul4x4" "$out/"
if [[ -L $out/Matmul4x4/LowerBound.olean ]]; then
    unlink "$out/Matmul4x4/LowerBound.olean"
fi
export LEAN_PATH="$out:$base"
lean=(lean +leanprover/lean4:v4.36.0)
module=Matmul4x4/Proofs/ResidualImage
"${lean[@]}" --root=candidate/lean -o "$out/$module.olean" "candidate/lean/$module.lean"
"${lean[@]}" work/Audit.lean
"${lean[@]}" --root=candidate/lean -o "$out/Matmul4x4/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean
"${lean[@]}" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
