#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
cache=(../attempt_0196_*/work/replay/.lake/build/lib/lean)
mkdir -p work/olean/Matmul4x4/Proofs
cp -as --update=none "$(realpath "${cache[0]}")"/Matmul4x4 work/olean/
lean_module=Matmul4x4/Proofs/IsotropicRestriction
bash work/lean.sh -o "work/olean/$lean_module.olean" "candidate/lean/$lean_module.lean"
if [[ -L work/olean/Matmul4x4/LowerBound.olean ]]; then
  rm work/olean/Matmul4x4/LowerBound.olean
fi
bash work/lean.sh -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
bash work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean | tee work/gate.log
bash work/lean.sh work/Audit.lean | tee work/axioms.log
python3 work/isotropic_probe.py > work/isotropic.json 2> work/isotropic.log
g++ -std=c++20 -O3 -Wall -Wextra work/restriction_search.cpp -o work/restriction_search
python3 work/restriction_cases.py > work/restriction_cases.txt
timeout 120s work/restriction_search < work/restriction_cases.txt > work/restriction_cliques.log
python3 work/compare.py | tee work/restriction_comparison.log
