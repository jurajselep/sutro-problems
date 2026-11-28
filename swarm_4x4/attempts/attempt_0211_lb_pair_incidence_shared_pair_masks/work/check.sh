#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
cache=$(find ../attempt_0203* -type d -path '*/work/obj' -print -quit)
mkdir -p work/obj/Matmul4x4/Proofs
cp -rsf "$(realpath "$cache")/Matmul4x4/." work/obj/Matmul4x4/
export LEAN_PATH="$PWD/work/obj"
lean +leanprover/lean4:v4.36.0 -o work/obj/Matmul4x4/Proofs/CommonImageIntersection.olean candidate/lean/Matmul4x4/Proofs/CommonImageIntersection.lean
if [ -f work/CommonImageFrontier.lean ]; then
  lean +leanprover/lean4:v4.36.0 work/CommonImageFrontier.lean
fi
