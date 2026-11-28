#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for module in Proofs/DependencyPaths Proofs/RankLossResult Proofs/NestedLabelSupport LowerBound; do
  path="Matmul4x4/$module"
  bash work/lean.sh -o "work/olean/$path.olean.tmp" "candidate/lean/$path.lean"
  mv "work/olean/$path.olean.tmp" "work/olean/$path.olean"
done
bash work/lean.sh work/Audit.lean
bash work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
