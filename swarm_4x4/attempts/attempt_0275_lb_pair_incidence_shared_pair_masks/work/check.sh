#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=(../attempt_0196*/work/replay/.lake/build/lib/lean)
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$PWD/${cache[0]}/." work/olean/
export LEAN_PATH="$PWD/work/olean:$PWD/${cache[0]}"
lean=(lean +leanprover/lean4:v4.36.0)
"${lean[@]}" -o work/olean/Matmul4x4/Proofs/SharedInverseTriples.olean \
  candidate/lean/Matmul4x4/Proofs/SharedInverseTriples.lean
if [[ -L work/olean/Matmul4x4/LowerBound.olean ]]; then unlink work/olean/Matmul4x4/LowerBound.olean; fi
"${lean[@]}" -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
"${lean[@]}" work/Audit.lean
