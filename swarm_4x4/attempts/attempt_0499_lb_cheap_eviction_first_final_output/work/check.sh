#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 work/pivot_probe.py
for m in Proofs/RankLossGates Proofs/RankLossResult Proofs/PivotObservation LowerBound; do
  target="work/olean/Matmul4x4/$m.olean"
  if [[ -L "$target" ]]; then unlink "$target"; fi
  bash work/lean.sh -o "$target" "candidate/lean/Matmul4x4/$m.lean"
done
bash work/lean.sh work/Audit.lean
python3 work/emit_controls.py
bash work/lean.sh work/Controls.lean
bash work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
