#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
objects=work/obj/Matmul4x4
bash work/lean.sh -o "$objects/Proofs/KernelSupportBranch.olean" candidate/lean/Matmul4x4/Proofs/KernelSupportBranch.lean
if [ -L "$objects/LowerBound.olean" ]; then unlink "$objects/LowerBound.olean"; fi
bash work/lean.sh -o "$objects/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean
bash work/lean.sh work/Audit.lean
bash work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
python3 work/support_replay.py --rank-four
python3 work/support_replay.py --support-full
bash work/lean.sh work/SupportFullWitness.lean
bash work/lean.sh work/SpanRankFourWitness.lean
