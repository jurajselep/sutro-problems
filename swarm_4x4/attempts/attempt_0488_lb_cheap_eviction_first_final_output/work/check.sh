#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for m in Proofs/LoomisWhitney Proofs/TwoFinalCuts Proofs/SlicedFinalCuts LowerBound; do
  path="Matmul4x4/$m"
  bash work/lean.sh --deps "candidate/lean/$path.lean" >/dev/null
  rm -f "work/olean/$path.olean"
  bash work/lean.sh -o "work/olean/$path.olean" "candidate/lean/$path.lean"
done
bash work/lean.sh work/Audit.lean
bash work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
