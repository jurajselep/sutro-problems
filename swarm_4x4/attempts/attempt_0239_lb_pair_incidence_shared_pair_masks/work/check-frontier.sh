#!/bin/bash
set -eu
bash work/check-integrated.sh
for source in ../attempt_0203*/work/obj/Matmul4x4/Proofs/Cap448*.olean; do
  target="work/olean/Matmul4x4/Proofs/$(basename "$source")"
  if ! test -e "$target"; then
    ln -s "$(realpath "$source")" "$target"
  fi
done
bash work/replay-lean.sh work/Cap448Refinement.lean
