#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=(../attempt_0196*/work/replay/.lake/build/lib/lean)
mkdir -p work/obj/Matmul4x4/Proofs
cp -as --update=none "$(realpath "${cache[0]}")/." work/obj/
rm -f work/obj/Matmul4x4/LowerBound.olean
export LEAN_PATH="$PWD/work/obj:$(realpath "${cache[0]}")"
for module in ExteriorQuotient SharedInverseTriples ExactQuotientJoin; do
  lean +leanprover/lean4:v4.36.0 -o "work/obj/Matmul4x4/Proofs/$module.olean" "candidate/lean/Matmul4x4/Proofs/$module.lean"
done
lean +leanprover/lean4:v4.36.0 -o work/obj/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
