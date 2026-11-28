#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/replay"
deps=(FiveFamilyGraph FiveFamilyCuts LeafEndpointProfile PhysicalFrontierCuts RestrictedKoszul)
objects="$PWD/.lake/build/lib/lean"
for module in "${deps[@]}"; do
  while [[ ! -f "$objects/Matmul4x4/Proofs/$module.olean" ]]; do sleep 1; done
done
export LEAN_PATH="$objects"
lean -o "$objects/Matmul4x4/LowerBound.olean" Matmul4x4/LowerBound.lean
lean Matmul4x4/Locked/CheckGate.lean
lean ../Audit.lean
