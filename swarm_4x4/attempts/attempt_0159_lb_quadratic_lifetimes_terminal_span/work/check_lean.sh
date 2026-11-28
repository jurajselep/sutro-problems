#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=(../attempt_0137_*/work/olean)
mkdir -p work/lib137
cp -as --update=none "$(realpath "${cache[0]}")"/. work/lib137/
export LEAN_PATH="$PWD/work/lib137"
lean +leanprover/lean4:v4.36.0 --root=candidate/lean -o work/lib137/Matmul4x4/Proofs/CutWindows.olean candidate/lean/Matmul4x4/Proofs/CutWindows.lean
for module in Proofs/RankLossResult LowerBound; do
  target="work/lib137/Matmul4x4/$module.olean"
  if [ -L "$target" ]; then rm "$target"; fi
  lean +leanprover/lean4:v4.36.0 --root=candidate/lean -o "$target" "candidate/lean/Matmul4x4/$module.lean"
done
lean +leanprover/lean4:v4.36.0 work/Audit.lean
