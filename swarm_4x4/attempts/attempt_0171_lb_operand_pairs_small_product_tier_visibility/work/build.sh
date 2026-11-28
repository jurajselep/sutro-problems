#!/bin/bash
set -eu
d=$(cd "$(dirname "$0")/.." && pwd)
export LEAN_PATH="$d/work/check"
for name in Matmul4x4/Proofs/SmallProductTierCovers Matmul4x4/LowerBound; do
    lean +leanprover/lean4:v4.36.0 --root="$d/candidate/lean" -o "$d/work/build.tmp.olean" "$d/candidate/lean/$name.lean"
    mv -T "$d/work/build.tmp.olean" "$d/work/check/$name.olean"
done
