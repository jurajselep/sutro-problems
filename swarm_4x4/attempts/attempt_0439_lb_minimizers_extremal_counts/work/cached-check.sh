#!/bin/bash
set -euo pipefail
export LEAN_PATH="$PWD/work/obj"
for m in CancellationComponentArithmetic SparseComponentCounts SparseComponentProgram SameTraceJoin; do
  target="work/obj/Matmul4x4/Proofs/$m.olean"
  if test -L "$target"; then unlink "$target"; fi
  lean -o "$target" "candidate/lean/Matmul4x4/Proofs/$m.lean"
done
