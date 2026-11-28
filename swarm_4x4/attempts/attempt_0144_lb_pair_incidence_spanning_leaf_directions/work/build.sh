#!/bin/bash
set -ue
d=$(cd "$(dirname "$0")/.." && pwd)
export LEAN_PATH="$d/work/check"
for name; do
  lean +leanprover/lean4:v4.36.0 --root="$d/candidate/lean" -o "$d/work/$name.tmp.olean" "$d/candidate/lean/Matmul4x4/Proofs/$name.lean"
  mv -T "$d/work/$name.tmp.olean" "$d/work/check/Matmul4x4/Proofs/$name.olean"
done
