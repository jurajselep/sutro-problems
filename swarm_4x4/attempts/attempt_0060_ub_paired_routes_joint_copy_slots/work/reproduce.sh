#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
bash work/probe.sh
g++ -O3 -shared -fPIC work/histories.cpp -o work/libhistories.so
"$py" work/histories.py
"$py" work/realize_histories.py
"$py" work/audit.py work/frozen.ir work/history_witness.ir
bash work/check_witness.sh work/history_witness.ir
g++ -O3 -shared -fPIC work/all_masks.cpp -o work/liball_masks.so
"$py" work/full_histories.py
"$py" work/full_histories.py --replay
"$py" work/replay_masks.py
