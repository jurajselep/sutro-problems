#!/bin/bash
set -eu
module=$1
out="$PWD/work/cache/Matmul4x4/Proofs/$module.olean"
if [ -L "$out" ]; then rm "$out"; fi
bash work/check.sh -o "$out" "$PWD/candidate/lean/Matmul4x4/Proofs/$module.lean"
