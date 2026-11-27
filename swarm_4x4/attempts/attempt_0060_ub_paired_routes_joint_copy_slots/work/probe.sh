#!/bin/bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
g++ -O3 -std=c++20 work/fork.cpp -o work/fork
"$py" work/topology.py --source work/frozen.ir --prepare --prices 20 --order 60
work/fork 666 45 1 < work/layout60.data > work/fork.raw
sort -n -u work/fork.raw > work/fork.txt
wc -l work/fork.txt
"$py" work/topology.py --order 60 --shortlist work/fork.txt --cutoff 666 --time 0.45
