#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=(../attempt_0196*/work/replay/.lake/build/lib/lean)
cp -as --update=none "$PWD/${cache[0]}/." work/olean/
export LEAN_PATH="$PWD/work/olean"
leanbin=(lean +leanprover/lean4:v4.36.0)
mkdir -p work/olean/Matmul4x4/Proofs
"${leanbin[@]}" -o work/olean/Matmul4x4/Proofs/TaggedFailurePairs.olean \
  candidate/lean/Matmul4x4/Proofs/TaggedFailurePairs.lean
"${leanbin[@]}" -o work/olean/Matmul4x4/Proofs/TaggedFailureCapacity.olean \
  candidate/lean/Matmul4x4/Proofs/TaggedFailureCapacity.lean
"${leanbin[@]}" work/Audit.lean
"${leanbin[@]}" work/Counterexample.lean
