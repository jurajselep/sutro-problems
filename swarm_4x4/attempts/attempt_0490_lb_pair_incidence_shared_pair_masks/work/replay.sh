#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
bash work/check.sh work/Imports.lean >/dev/null
for source in ../attempt_0203*/work/obj/Matmul4x4/Proofs/Cap448*.olean; do
  ln -snf "$(realpath "$source")" "work/obj/Matmul4x4/Proofs/$(basename "$source")"
done
for name in TwoMajorEndpointCut LeafPairTable; do
  bash work/check.sh -o "work/obj/Matmul4x4/Proofs/$name.olean" "candidate/lean/Matmul4x4/Proofs/$name.lean"
done
if [ -L work/obj/Matmul4x4/LowerBound.olean ]; then unlink work/obj/Matmul4x4/LowerBound.olean; fi
bash work/check.sh -o work/obj/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
bash work/check.sh work/Cap448EndpointReplay.lean
bash work/check.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
python3 work/single_major.py
