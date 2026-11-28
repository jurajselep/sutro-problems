#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=(../attempt_0196*/work/replay/.lake/build/lib/lean)
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$PWD/${cache[0]}/." work/olean/
export LEAN_PATH="$PWD/work/olean"
lean +leanprover/lean4:v4.36.0 -o work/olean/Matmul4x4/Proofs/TightCharacterCover.olean \
  candidate/lean/Matmul4x4/Proofs/TightCharacterCover.lean
lean +leanprover/lean4:v4.36.0 work/Audit.lean
