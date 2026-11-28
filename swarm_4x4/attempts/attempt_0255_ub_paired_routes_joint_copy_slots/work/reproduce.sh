#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
for module in slots budget; do
    g++ -std=c++20 -O3 -shared -fPIC "work/$module.cpp" -o "work/${module}7.so"
done
g++ -std=c++20 -O3 -shared -fPIC work/free_gaps.cpp -o work/free_gaps.so
g++ -std=c++20 -O3 -shared -fPIC work/window_pricer.cpp -o work/window_pricer.so
"$py" - <<'PY'
import sys
import numpy as np
sys.path.insert(0,'work')
from budget_master import Model, SCALE, W, enumerate_routes, solve
from semantic_scout import shape
seed = W/'pairs_000_seed.ir'
dual = np.load(W/'tie_pairs_000_dual.npy')
model = Model(seed,shape(seed))
bound,ready,truncated = enumerate_routes(model,dual,3,665,3000)
assert (bound,ready,truncated,len(model.columns)) == (665*SCALE,True,0,2452)
assert solve(model,665,20,'reproduced',diversify=True,focus=(29,30)) == 665
PY
cmp candidate/best_4x4.ir work/reproduced_budget_665.ir
"$py" work/swapped_replay.py candidate/best_4x4.ir --replay-calibrated --crosscheck
"$py" work/audit_routes.py work/control.ir candidate/best_4x4.ir
bash ../attempt_0060_ub_paired_routes_joint_copy_slots/work/check_witness.sh candidate/best_4x4.ir
