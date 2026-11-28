#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
proofs=candidate/lean/Matmul4x4/Proofs
objects=work/obj/Matmul4x4
bash work/check.sh -o "$objects/Proofs/RankLossBranch.olean" "$proofs/RankLossBranch.lean"
if [ -L "$objects/LowerBound.olean" ]; then rm "$objects/LowerBound.olean"; fi
bash work/check.sh -o "$objects/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean
bash work/check.sh work/Audit.lean | tee work/audit.log
bash work/check.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean | tee work/gate.log
PYTHONDONTWRITEBYTECODE=1 python3 work/physical_counterexample.py
bash work/check.sh work/Counterexample.lean | tee work/counterexample_lean.log
python3 work/star_profiles.py
python3 work/frontier_patch.py
python3 work/major_overlap.py
