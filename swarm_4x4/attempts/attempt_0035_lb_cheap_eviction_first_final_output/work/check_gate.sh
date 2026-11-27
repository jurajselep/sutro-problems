#!/bin/bash
set -eu
attempt=$PWD
root="$attempt/work/lean"
src="$attempt/candidate/lean"
cd ../../lean_proj
export LEAN_PATH="$root"
lean --root="$src" -o "$root/Matmul4x4/Proofs/ResidentCut.olean" "$src/Matmul4x4/Proofs/ResidentCut.lean"
target="$root/Matmul4x4/LowerBound.olean"
if [[ -L "$target" ]]; then
  rm "$target"
fi
lean --root="$src" -o "$target" "$src/Matmul4x4/LowerBound.lean"
lean --root="$root" "$attempt/work/Audit.lean"
lean Matmul4x4/Locked/CheckGate.lean
