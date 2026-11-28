#!/bin/bash
set -eu
proofs=candidate/lean/Matmul4x4/Proofs
cache=work/olean/Matmul4x4/Proofs
bash work/replay-lean.sh -o "$cache/PhysicalFrontierCuts.olean" "$proofs/PhysicalFrontierCuts.lean"
bash work/replay-lean.sh -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
bash work/replay-lean.sh work/Audit.lean
