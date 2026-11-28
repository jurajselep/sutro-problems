#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
g++ -O3 -march=native -std=c++20 work/frontier.cpp -o work/frontier
"$py" work/search.py --beam 0 --label bitplane-pilot > work/bitplane-pilot.log
windows="$("$py" -c 'print(",".join(f"{i}:{min(137,i+w)}" for w in (18,24,34) for i in range(0,124,4)))')"
"$py" work/search.py --beam 3300 --target 667 --boundary turnover --swaps 5 --samples 3 --windows "$windows" --label broad > work/broad.log
"$py" work/walk.py > work/walk.log
cmp work/walk.ir candidate/best_4x4.ir
bash work/verify.sh
