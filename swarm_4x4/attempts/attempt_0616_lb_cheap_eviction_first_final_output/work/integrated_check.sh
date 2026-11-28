#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=$(realpath ../attempt_0602_lb_449_compact_proof_bounded_selector_certificate_replay/work/test/.lake/build/lib/lean)
ln -sf "$cache/Matmul4x4/UpperBound.olean" work/olean/Matmul4x4/UpperBound.olean
bash work/check.sh --root=candidate/lean -o work/olean/Matmul4x4/Proofs/SlicedFinalCuts.olean candidate/lean/Matmul4x4/Proofs/SlicedFinalCuts.lean
bash work/check.sh --root=candidate/lean -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
bash work/check.sh work/Audit.lean
bash work/check.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
