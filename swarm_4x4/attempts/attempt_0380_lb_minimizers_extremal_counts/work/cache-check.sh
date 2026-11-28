#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0196_*/work/replay/.lake/build/lib/lean)
cache=$PWD/work/join-olean
mkdir -p "$cache"
cp -as --update=none "$base"/. "$cache/"
out=$cache/Matmul4x4/Proofs
export LEAN_PATH=$cache
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
cd candidate/lean
for mod in LoomisWhitney TwoFinalCuts EntranceLoss FootprintCuts HallInjection ComponentHall HallFrontier448 RankLossBranch NearFamilyParity PairedProducerCut SharedTrace448; do
  rm -f "$out/$mod.olean"
  lean -o "$out/$mod.olean" "Matmul4x4/Proofs/$mod.lean"
done
rm -f "$out/../LowerBound.olean"
lean -o "$out/../LowerBound.olean" Matmul4x4/LowerBound.lean
