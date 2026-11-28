#!/bin/bash
set -eu
base=../../snapshots/snap_0196_adeae94f_479ce782
cmp "$base/best_4x4.ir" candidate/best_4x4.ir
for n in 0388 0389 0390 0392; do
  peers=(../attempt_"${n}"_*)
  peer=${peers[0]}/candidate
  cmp "$base/best_4x4.ir" "$peer/best_4x4.ir"
  diff -ruN "$base/lean/Matmul4x4/Proofs" "$peer/lean/Matmul4x4/Proofs" > "work/proofs-$n.diff" || test "$?" -eq 1
  diff -u "$base/lean/Matmul4x4/LowerBound.lean" "$peer/lean/Matmul4x4/LowerBound.lean" > "work/entry-$n.diff" || test "$?" -eq 1
  rg '^diff ' "work/proofs-$n.diff"
done
