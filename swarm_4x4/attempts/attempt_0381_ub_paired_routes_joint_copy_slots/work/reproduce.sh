#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
g++ -std=c++20 -O3 -shared -fPIC work/slots.cpp -o work/slots7.so
g++ -std=c++20 -O3 -shared -fPIC work/budget.cpp -o work/budget7.so
g++ -std=c++20 -O3 -shared -fPIC work/free_gaps.cpp -o work/free_gaps.so
"$py" work/handoff.py mixed --cap 665 --iterations 34 --local-slots --copy-mode first --highs --solve-seconds 9 --only-case 99
cmp work/mixed_665_1_0099_first_budget_665.ir candidate/best_4x4.ir
"$py" work/audit_routes.py work/control.ir candidate/best_4x4.ir
"$py" work/fixed_check.py candidate/best_4x4.ir
"$py" work/check_handoff.py candidate/best_4x4.ir
bash work/check.sh candidate/best_4x4.ir work/check_reproduced
