#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p work/lib
cache=(../attempt_0146_*/work/replay)
cp -as --update=none "$(realpath "${cache[0]}")"/. work/lib/
export LEAN_PATH="$PWD/work/lib"
for module in Proofs/ResidualRanks Proofs/ResidualWindows LowerBound; do
  target="work/lib/Matmul4x4/$module.olean"
  if [ -L "$target" ]; then rm "$target"; fi
  lean +leanprover/lean4:v4.36.0 --root=candidate/lean -o "$target" "candidate/lean/Matmul4x4/$module.lean"
done
lean +leanprover/lean4:v4.36.0 work/Audit.lean
lean +leanprover/lean4:v4.36.0 ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
