#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
shared=$(cd "$root/../.." && pwd)
export LEAN_PATH="$root/work/lean:$shared/lean_proj/.lake/build/lib/lean"
cd "$shared/lean_proj"
proofs="$root/candidate/lean/Matmul4x4/Proofs"
cached="$root/work/lean/Matmul4x4/Proofs"
for module in ResidentCut ExactProducts UntouchedRank CheapScan CheapForms; do
    if [[ ! -f "$cached/$module.olean" || "$proofs/$module.lean" -nt "$cached/$module.olean" ]]; then
        lean --root="$root/candidate/lean" -o "$cached/$module.olean" "$proofs/$module.lean"
    fi
done
lean --root="$root/candidate/lean" -o "$root/work/lean/Matmul4x4/LowerBound.olean" "$root/candidate/lean/Matmul4x4/LowerBound.lean"
lean Matmul4x4/Locked/CheckGate.lean
