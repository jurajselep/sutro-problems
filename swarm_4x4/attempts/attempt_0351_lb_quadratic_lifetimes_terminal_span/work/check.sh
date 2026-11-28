#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0196*/work/replay)/.lake/build/lib/lean
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$base/Matmul4x4/." work/olean/Matmul4x4/
export LEAN_PATH="$PWD/work/olean:$base"
lean_cmd=(lean +leanprover/lean4:v4.36.0)
module=Matmul4x4/Proofs/CheapSuffixQuotient
"${lean_cmd[@]}" --root=candidate/lean -o "work/olean/$module.olean" "candidate/lean/$module.lean"
"${lean_cmd[@]}" work/Audit.lean
lower=work/olean/Matmul4x4/LowerBound.olean
if [[ -L "$lower" ]]; then rm "$lower"; fi
"${lean_cmd[@]}" --root=candidate/lean -o "$lower" candidate/lean/Matmul4x4/LowerBound.lean
"${lean_cmd[@]}" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
