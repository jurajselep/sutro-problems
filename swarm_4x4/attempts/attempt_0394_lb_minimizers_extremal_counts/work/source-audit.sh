#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
root=../..
baseline=("$root"/snapshots/snap_0196_*)
candidate=candidate/lean/Matmul4x4
for id in 0375 0376 0378 0379; do
    parent=("$root"/attempts/attempt_${id}_*)
    tree="${parent[0]}/candidate/lean/Matmul4x4"
    status=0
    diff -rNu "${baseline[0]}/lean/Matmul4x4/Proofs" "$tree/Proofs" > "work/proofs-${id}.diff" || status=$?
    test "$status" -eq 1
    status=0
    diff -u "${baseline[0]}/lean/Matmul4x4/LowerBound.lean" "$tree/LowerBound.lean" > "work/entry-${id}.diff" || status=$?
    test "$status" -eq 1
    cmp "${parent[0]}/candidate/best_4x4.ir" candidate/best_4x4.ir
done
cmp "${baseline[0]}/best_4x4.ir" candidate/best_4x4.ir
diff -qr "${baseline[0]}/lean/Matmul4x4" "$candidate" || test "$?" -eq 1
sha256sum candidate/best_4x4.ir work/visibility448.txt
