#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=$(realpath ../attempt_0196*/work/replay)/.lake/build/lib/lean
out="$PWD/work/cached"
mkdir -p "$out/Matmul4x4/Proofs"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
cp -as --update=none "$cache/Matmul4x4/." "$out/Matmul4x4/"
export LEAN_PATH="$out"
for module in RankLossGates RankLossResult OppositePanelDeadline UnopenedFlattening CutProductSplit PanelFlatteningCut; do
  obj="$out/Matmul4x4/Proofs/$module.olean"
  if [[ -L "$obj" ]]; then rm "$obj"; fi
  lean --root=candidate/lean -o "$obj" "candidate/lean/Matmul4x4/Proofs/$module.lean"
done
obj="$out/Matmul4x4/LowerBound.olean"
if [[ -L "$obj" ]]; then rm "$obj"; fi
lean --root=candidate/lean -o "$obj" candidate/lean/Matmul4x4/LowerBound.lean
lean work/Audit.lean
lean ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
