#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p work/lib/Matmul4x4/Proofs
cache=(../attempt_0146_*/work/replay)
cp -as --update=none "$(realpath "${cache[0]}")"/. work/lib/
export LEAN_PATH="$PWD/work/lib"
for module in Proofs/DependencyPaths Proofs/RankLossResult Proofs/ComponentLifetime LowerBound; do
  target="work/lib/Matmul4x4/$module.olean"
  if [ -L "$target" ]; then rm "$target"; fi
  lean +leanprover/lean4:v4.36.0 --root=candidate/lean -o "work/lib/Matmul4x4/$module.olean" "candidate/lean/Matmul4x4/$module.lean"
done
lean +leanprover/lean4:v4.36.0 work/Audit.lean
