#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD/candidate/lean"
cache="$PWD/work/cache"
base=(../attempt_0407_*/work/replay/.lake/build/lib/lean)
mkdir -p "$cache"
cp -as --update=none "$(realpath "${base[0]}")/Matmul4x4" "$cache/"
export LEAN_PATH="$cache:$(realpath "${base[0]}")"
for mod in RankLossGates ProductTagSpectrum PairedReadChannels SignLift QuadraticWittCores TaggedReadCut; do
  name=Matmul4x4/Proofs/$mod
  rm -f "$cache/$name.olean"
  lean +leanprover/lean4:v4.36.0 --root="$root" -o "$cache/$name.olean" "$root/$name.lean"
done
