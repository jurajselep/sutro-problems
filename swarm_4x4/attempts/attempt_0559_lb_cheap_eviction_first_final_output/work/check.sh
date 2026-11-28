#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
mkdir -p work/panel_olean
cp -as --update=none "$base/." work/panel_olean/
for mod in Proofs/RankLossGates Proofs/RankLossResult Proofs/OppositePanelDeadline LowerBound; do
  out="work/panel_olean/Matmul4x4/$mod.olean"
  if [[ -L "$out" ]]; then unlink "$out"; fi
  bash work/panel-lean.sh -o "$out" "candidate/lean/Matmul4x4/$mod.lean"
done
bash work/panel-lean.sh work/Audit.lean
bash work/panel-lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
