#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=$(realpath ../attempt_0196*/work/replay)/.lake/build/lib/lean
out="$PWD/work/olean"
mkdir -p "$out/Matmul4x4/Proofs"
cp -as --update=none "$cache/Matmul4x4/." "$out/Matmul4x4/"
export LEAN_PATH="$out:$cache"
lean=(lean +leanprover/lean4:v4.36.0)
"${lean[@]}" --root=candidate/lean -o "$out/Matmul4x4/Proofs/UnopenedFlattening.olean" candidate/lean/Matmul4x4/Proofs/UnopenedFlattening.lean
if [[ ${1:-} == gate ]]; then
  [[ ! -L "$out/Matmul4x4/LowerBound.olean" ]] || unlink "$out/Matmul4x4/LowerBound.olean"
  "${lean[@]}" --root=candidate/lean -o "$out/Matmul4x4/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean
  "${lean[@]}" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
fi
