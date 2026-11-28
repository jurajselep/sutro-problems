#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
bash work/rebuild.sh Proofs/DependencyPaths Proofs/RankLossGates Proofs/EvictionCharge Proofs/NestedPivotResidency LowerBound
bash work/lean.sh work/Audit.lean
bash work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
