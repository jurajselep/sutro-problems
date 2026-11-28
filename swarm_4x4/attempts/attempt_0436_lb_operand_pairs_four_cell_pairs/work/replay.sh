#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
proofs=candidate/lean/Matmul4x4/Proofs
objects=work/obj/Matmul4x4
bash work/lean.sh -o "$objects/Proofs/NearSpanBranch.olean" "$proofs/NearSpanBranch.lean"
if [ -L "$objects/LowerBound.olean" ]; then unlink "$objects/LowerBound.olean"; fi
bash work/lean.sh -o "$objects/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean
bash work/lean.sh work/Audit.lean
bash work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
python3 work/rank_census.py
python3 work/span_witness.py
bash work/lean.sh work/SpanWitness.lean
python3 work/span_witness.py --omit-full
bash work/lean.sh work/SpanNoFullWitness.lean
python3 work/span_witness.py --rank-four
bash work/lean.sh work/SpanRankFourWitness.lean
