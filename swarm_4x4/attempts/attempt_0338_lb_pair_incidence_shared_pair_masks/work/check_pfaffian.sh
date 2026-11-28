#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=(../attempt_0196*/work/replay/.lake/build/lib/lean)
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$PWD/${cache[0]}/." work/olean/
if test -L work/olean/Matmul4x4/LowerBound.olean; then
  unlink work/olean/Matmul4x4/LowerBound.olean
fi
export LEAN_PATH="$PWD/work/olean"
leanbin=(lean +leanprover/lean4:v4.36.0)
"${leanbin[@]}" -o work/olean/Matmul4x4/Proofs/PrincipalPfaffianProbe.olean \
  candidate/lean/Matmul4x4/Proofs/PrincipalPfaffianProbe.lean
"${leanbin[@]}" -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
"${leanbin[@]}" work/PfaffianAudit.lean
