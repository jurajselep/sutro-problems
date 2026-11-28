#!/usr/bin/env bash
set -eu
cache=(../attempt_0196*/work/replay/.lake/build/lib/lean)
mkdir -p work/olean
cp -as --update=none "$PWD/${cache[0]}/." work/olean/
export LEAN_PATH="$PWD/work/olean"
compile() {
  local target="work/olean/Matmul4x4/Proofs/$1.olean"
  if test -L "$target"; then unlink "$target"; fi
  lean +leanprover/lean4:v4.36.0 -o "$target" "candidate/lean/Matmul4x4/Proofs/$1.lean"
}
compile ParitySupport
compile SlotComponentRank
if test -L work/olean/Matmul4x4/LowerBound.olean; then unlink work/olean/Matmul4x4/LowerBound.olean; fi
lean +leanprover/lean4:v4.36.0 -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
lean +leanprover/lean4:v4.36.0 work/Audit.lean
lean +leanprover/lean4:v4.36.0 ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
