#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
cache=(../attempt_0100_*/work/clean-project/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean"
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$(realpath "${cache[0]}")"/Matmul4x4/. work/olean/Matmul4x4/
lean +leanprover/lean4:v4.36.0 --root=candidate/lean \
  -o work/olean/Matmul4x4/Proofs/ResidualRanks.olean \
  candidate/lean/Matmul4x4/Proofs/ResidualRanks.lean
lean +leanprover/lean4:v4.36.0 work/Audit.lean
# Remove the local cached symlink before emitting the candidate object.
rm -f work/olean/Matmul4x4/LowerBound.olean
lean +leanprover/lean4:v4.36.0 --root=candidate/lean \
  -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
locked=(../attempt_0100_*/work/clean-project/Matmul4x4/Locked/CheckGate.lean)
lean +leanprover/lean4:v4.36.0 "${locked[0]}"
