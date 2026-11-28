#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
cache=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/objects"
mkdir -p "$LEAN_PATH/Matmul4x4/"{Proofs,Locked}
for source in "$cache"/Matmul4x4/*.olean "$cache"/Matmul4x4/{Proofs,Locked}/*.olean; do
    case "${source##*/}" in LowerBound.olean) continue ;; esac
    ln -sf "$source" "$LEAN_PATH/${source#"$cache"/}"
done
for module in Proofs/OneTouchDerivative Proofs/NestedResidency Proofs/DerivativeResidency LowerBound; do
    path="Matmul4x4/$module"
    lean --root=candidate/lean -o "$LEAN_PATH/$path.olean" "candidate/lean/$path.lean"
done
lean work/Audit.lean
lean ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
