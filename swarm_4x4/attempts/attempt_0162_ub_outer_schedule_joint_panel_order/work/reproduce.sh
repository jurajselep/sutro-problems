#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
g++ -std=c++20 -Wall -Wextra -O3 work/frontier.cpp -o work/frontier
"$py" work/search.py work/frozen.ir --windows 77:89,86:99,104:117,111:123,119:137 --flex 6 --ingress 4 --prefix ingress_probe
"$py" work/search.py work/frozen.ir --windows 79:137,90:137,96:137,105:137 --flex 16 --ingress 5 --spine 13 --radius 2 --band 16 --repeats 12 --limit 25000 --slack 2 --late-residency --prefix resident
"$py" work/search.py work/frozen.ir --windows 79:137,82:137,85:137 --force 118:2 --prefer 112,118,122,126,128,141,159,129,158,162,166,167,168 --flex 20 --ingress 1 --spine 9 --radius 2 --band 24 --repeats 15 --limit 35000 --slack 4 --cutoff 675 --prefix promote_replay
"$py" work/search.py work/frozen.ir --windows 102:137,109:137 --force 141:1 --prefer 118,122,126,141,145,149,153,157,148,152,156,158,159 --flex 16 --ingress 5 --spine 3 --radius 2 --band 25 --repeats 14 --limit 45000 --slack 10 --cutoff 676 --late-residency --prefix cheapb1repro
"$py" work/check_small.py
bash ../attempt_0088_ub_outer_schedule_joint_panel_order/work/verify.sh candidate/best_4x4.ir
