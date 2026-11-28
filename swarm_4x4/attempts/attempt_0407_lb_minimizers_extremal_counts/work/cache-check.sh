#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD/work/join"
cache="$PWD/work/cache"
base=(../attempt_0394_*/work/replay/.lake/build/lib/lean)
mkdir -p "$cache"
cp -as --update=none "$(realpath "${base[0]}")/Matmul4x4" "$cache/"
for pair in '0388 CheapScan NearTierCovers' '0390 SimultaneousLeafRank' '0392 EpochResidualRanks'; do
  set -- $pair
  peers=(../attempt_"${1}"_*)
  shift
  for name do
    rm -f "$cache/Matmul4x4/Proofs/$name.olean"
    ln -s "$(realpath "${peers[0]}/work/olean/Matmul4x4/Proofs/$name.olean")" "$cache/Matmul4x4/Proofs/$name.olean"
  done
done
export LEAN_PATH="$cache"
compile() {
  rm -f "$cache/$1.olean"
  lean +leanprover/lean4:v4.36.0 --root="$root" -o "$cache/$1.olean" "$root/$1.lean"
}
compile Matmul4x4/Proofs/SimultaneousLeafRank
compile Matmul4x4/Proofs/FinalSupport
compile Matmul4x4/Proofs/PermanentOutputCuts
compile Matmul4x4/LowerBound
lean +leanprover/lean4:v4.36.0 ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
