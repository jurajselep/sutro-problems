#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
bash work/overlay.sh
python3 work/frontier_hall.py > work/frontier-hall.jsonl
python3 work/pair_rank.py > work/probe.log
for module in HallInjection ComponentHall HallFrontier448; do
  bash work/lean.sh -o "work/olean/Matmul4x4/Proofs/$module.olean" \
    "candidate/lean/Matmul4x4/Proofs/$module.lean"
done
bash work/lean.sh -o work/olean/Matmul4x4/LowerBound.olean \
  candidate/lean/Matmul4x4/LowerBound.lean
bash work/lean.sh work/Audit.lean
bash work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
