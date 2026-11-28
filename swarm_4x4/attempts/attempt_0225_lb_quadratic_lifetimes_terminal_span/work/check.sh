#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=(../attempt_0196_*/work/replay)
export LEAN_PATH="$PWD/work/olean:$(realpath "${base[0]}")/.lake/build/lib/lean"
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$(realpath "${base[0]}")/.lake/build/lib/lean/Matmul4x4/." work/olean/Matmul4x4/
if [ -L work/olean/Matmul4x4/LowerBound.olean ]; then rm work/olean/Matmul4x4/LowerBound.olean; fi
lean +leanprover/lean4:v4.36.0 --root=candidate/lean -o work/olean/Matmul4x4/Proofs/TaggedCut.olean candidate/lean/Matmul4x4/Proofs/TaggedCut.lean
lean +leanprover/lean4:v4.36.0 work/Audit.lean
lean +leanprover/lean4:v4.36.0 work/Control.lean
lean +leanprover/lean4:v4.36.0 --root=candidate/lean -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
lean +leanprover/lean4:v4.36.0 ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
