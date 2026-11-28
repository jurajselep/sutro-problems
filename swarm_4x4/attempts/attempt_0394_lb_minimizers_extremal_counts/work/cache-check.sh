#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=(../../attempts/attempt_0196_*/work/replay/.lake/build/lib/lean)
mkdir -p work/objects
cp -as --update=none "$(realpath "${base[0]}")/." work/objects/
export LEAN_PATH="$PWD/work/objects"
compile() {
    local module=$1 target="work/objects/Matmul4x4/$1.olean"
    if [[ -L $target ]]; then unlink "$target"; fi
    lean +leanprover/lean4:v4.36.0 -o "$target" "candidate/lean/Matmul4x4/$module.lean"
}
for module in ParitySupport SlotComponentRank NearTwinLeaves BackwardQuadraticReads CoefficientOrigins RelayElimination SharedCharacterCharge; do
    compile "Proofs/$module"
done
compile LowerBound
lean +leanprover/lean4:v4.36.0 work/Audit.lean
