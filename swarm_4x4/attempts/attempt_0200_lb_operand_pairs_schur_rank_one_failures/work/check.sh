#!/bin/bash
set -eu
a=$(cd "$(dirname "$0")/.." && pwd)
export LEAN_PATH="$a/work/obj"
exec lean +leanprover/lean4:v4.36.0 --root="$a/candidate/lean" -o "$a/work/obj/Matmul4x4/Proofs/$1.olean" "$a/candidate/lean/Matmul4x4/Proofs/$1.lean"
