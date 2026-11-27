#!/bin/bash
# Run from the attempt directory.
set -euo pipefail
cache=(../attempt_0032*/work/build/.lake/build/lib/lean)
mkdir -p work/cache
# Refresh only the untouched dependencies from the baseline.
cp -asn "$(realpath "${cache[0]}")"/. work/cache/
if test -L work/cache/Matmul4x4/LowerBound.olean; then
    unlink work/cache/Matmul4x4/LowerBound.olean
fi
work/lean-local -o work/cache/Matmul4x4/Proofs/WeightedQuadratic.olean \
    candidate/lean/Matmul4x4/Proofs/WeightedQuadratic.lean
work/lean-local -o work/cache/Matmul4x4/LowerBound.olean \
    candidate/lean/Matmul4x4/LowerBound.lean
work/lean-local ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
