#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=(../attempt_0196*/work/replay/.lake/build/lib/lean)
mkdir -p work/olean
cp -as --update=none "$PWD/${cache[0]}/." work/olean/
export LEAN_PATH="$PWD/work/olean"
lean=(lean +leanprover/lean4:v4.36.0)
"${lean[@]}" -o work/olean/Matmul4x4/Proofs/TruncatedFieldBlock.olean \
  candidate/lean/Matmul4x4/Proofs/TruncatedFieldBlock.lean
"${lean[@]}" work/Audit.lean
