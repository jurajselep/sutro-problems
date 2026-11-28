#!/bin/bash
set -eu
old=$(echo ../../attempts/attempt_0129_*/work/check)
export LEAN_PATH="$PWD/work/olean:$(realpath "$old")"
for file in "$@"; do
  lean +leanprover/lean4:v4.36.0 --root=candidate/lean -o "work/olean/Matmul4x4/$file.olean" "candidate/lean/Matmul4x4/$file.lean"
done
