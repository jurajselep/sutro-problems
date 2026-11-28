#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
mkdir -p work/obj
cp -as --update=none "$base"/. work/obj/
for source in ../attempt_0203*/work/obj/Matmul4x4/Proofs/Cap448*.olean; do
  ln -snf "$(realpath "$source")" "work/obj/Matmul4x4/Proofs/$(basename "$source")"
done
bash work/check.sh -o work/obj/Matmul4x4/Proofs/TightNearPair.olean   candidate/lean/Matmul4x4/Proofs/TightNearPair.lean
if [[ -L work/obj/Matmul4x4/LowerBound.olean ]]; then
  unlink work/obj/Matmul4x4/LowerBound.olean
fi
bash work/check.sh -o work/obj/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
bash work/check.sh work/Cap448NearPairReplay.lean
bash work/check.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
python3 work/probe.py
