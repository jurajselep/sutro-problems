#!/bin/bash
set -eu
base=candidate/lean/Matmul4x4
cache=work/olean/Matmul4x4
for module in Proofs/CheapScan Proofs/NearTierCovers LowerBound; do
  work/lean.sh -o "$cache/$module.olean" "$base/$module.lean"
done
work/lean.sh work/Audit.lean
