#!/bin/bash
set -eu
w=$(cd "$(dirname "$0")" && pwd)
attempts=$(realpath "$w/../..")
repo=$(realpath "$attempts/../..")
source_dir=$(realpath "$attempts"/attempt_0055*/work)
g++ -O3 -std=c++20 -I"$source_dir" "$w/high_read.cpp" -o "$w/high-read"
# The original single-core search completed 1,404 deterministic singles and
# 255,966 seeded random draws. Replaying the exact draw count removes timing noise.
cpu=${1:-23}
taskset -c "$cpu" "$w/high-read" "$w/control.ir" "$w/" 300 255966
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c "$cpu" "$repo/swarm_4x4/.venv/bin/python" "$w/price.py"
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c "$cpu" "$repo/swarm_4x4/.venv/bin/python" "$w/select_tie.py"
mkdir -p "$w/coverage"
g++ -O3 -std=c++20 -I"$source_dir" "$w/coverage.cpp" -o "$w/cover"
taskset -c "$cpu" "$w/cover" "$w/control.ir" "$w/coverage/" 300 26000
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c "$cpu" "$repo/swarm_4x4/.venv/bin/python" "$w/cut_flow.py"
