#!/bin/bash
set -eu
attempt=$PWD
root="$attempt/work/lean"
src="$attempt/candidate/lean"
cd ../../lean_proj
export LEAN_PATH="$root"
target="$root/Matmul4x4/Proofs/SpaceTime.olean"
if [[ -L "$target" ]]; then
  rm "$target"
fi
lean --root="$src" -o "$target" "$src/Matmul4x4/Proofs/SpaceTime.lean"
lean --root="$root" -o "$root/Matmul4x4/Proofs/ResidentCut.olean" "$root/Matmul4x4/Proofs/ResidentCut.lean"
lean --root="$root" "$root/NewLower.lean"
