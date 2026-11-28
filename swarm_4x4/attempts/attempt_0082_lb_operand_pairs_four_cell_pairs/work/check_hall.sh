#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD/work/check"
run() { lean +leanprover/lean4:v4.36.0 "$@"; }
dir=work/check/Matmul4x4
for name in CheapScan CheapForms; do
  rm -f "$dir/Proofs/$name.olean"
  run -o "$dir/Proofs/$name.olean" "candidate/lean/Matmul4x4/Proofs/$name.lean"
done
run -o "$dir/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean
run work/Audit.lean
run ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
