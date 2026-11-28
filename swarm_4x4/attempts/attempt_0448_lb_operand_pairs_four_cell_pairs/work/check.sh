#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p work/olean/Matmul4x4/Proofs
cache=(../attempt_0196_*/work/replay/.lake/build/lib/lean)
# Build a private overlay because Lean resolves a package from the first matching root.
cp -asn "$(realpath "${cache[0]}")"/Matmul4x4 work/olean/ 2>/dev/null || true
if [[ -L work/olean/Matmul4x4/LowerBound.olean ]]; then
  rm work/olean/Matmul4x4/LowerBound.olean
fi
work/lean.sh -o work/olean/Matmul4x4/Proofs/OperandWindows.olean candidate/lean/Matmul4x4/Proofs/OperandWindows.lean
work/lean.sh -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
work/lean.sh work/WindowReplay.lean
