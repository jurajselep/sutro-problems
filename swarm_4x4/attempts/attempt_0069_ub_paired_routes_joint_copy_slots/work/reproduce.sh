#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
for src in all_masks window_price interval_price; do
    lib=$src
    case "$src" in window_price) lib=window ;; interval_price) lib=interval ;; esac
    g++ -O3 -march=native -shared -fPIC "work/$src.cpp" -o "work/lib$lib.so"
done
"$py" work/search.py control
"$py" work/search.py scan 7000
"$py" work/window.py scan 103 112
"$py" work/window.py scan 64 73
"$py" work/recolor_window.py 103 65
"$py" work/compound.py ties
"$py" work/compare.py work/frozen.ir work/winner_20105.ir work/winner_20108.ir
bash work/check_witness.sh work/winner_20108.ir
"$py" work/insert_fork.py
"$py" work/compare.py work/frozen.ir work/best_changed_fork.ir
bash work/check_witness.sh work/best_changed_fork.ir
