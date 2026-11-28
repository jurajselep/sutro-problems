#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_PATH="$PWD/work/cache"
for module in FiveFamilyProgram FiveFamilyGraph ReentryEscrow ReentryCut PuncturedLeafCut; do
  path="$LEAN_PATH/Matmul4x4/Proofs/$module.olean"
  if [[ -L "$path" ]]; then unlink "$path"; fi
  if [[ ! -f "$path" ]]; then
    lean +leanprover/lean4:v4.36.0 -o "$path" "candidate/lean/Matmul4x4/Proofs/$module.lean"
  fi
done
file="$LEAN_PATH/Matmul4x4/LowerBound.olean"
if [[ -L "$file" ]]; then unlink "$file"; fi
lean +leanprover/lean4:v4.36.0 -o "$file" candidate/lean/Matmul4x4/LowerBound.lean
lean +leanprover/lean4:v4.36.0 ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
