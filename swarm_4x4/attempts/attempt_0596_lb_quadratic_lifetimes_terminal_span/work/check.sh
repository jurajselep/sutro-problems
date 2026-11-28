#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=$(realpath ../attempt_0196*/work/replay)/.lake/build/lib/lean
out="$PWD/work/olean"
mkdir -p "$out/Matmul4x4/Proofs"
cp -as --update=none "$cache/Matmul4x4/." "$out/Matmul4x4/"
if [[ -L "$out/Matmul4x4/LowerBound.olean" ]]; then
  unlink "$out/Matmul4x4/LowerBound.olean"
fi
export LEAN_PATH="$out"
run=(lean +leanprover/lean4:v4.36.0)
"${run[@]}" --root=candidate/lean -o "$out/Matmul4x4/Proofs/OutputTagDeadline.olean" \
  candidate/lean/Matmul4x4/Proofs/OutputTagDeadline.lean
"${run[@]}" --root=candidate/lean -o "$out/Matmul4x4/LowerBound.olean" \
  candidate/lean/Matmul4x4/LowerBound.lean
"${run[@]}" work/Audit.lean
"${run[@]}" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
