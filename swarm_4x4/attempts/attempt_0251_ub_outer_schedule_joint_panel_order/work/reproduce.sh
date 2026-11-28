#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
anchor=../attempt_0214_ub_outer_schedule_joint_panel_order/work/interleaved_anchor.ir
"$py" work/frontier_profiles.py --anchor "$anchor" \
  --windows 16:31,43:63,63:81,78:96,89:107,97:114,105:122,109:128,114:132,118:137 \
  --width 13 --band 6 --spine 4 --retain 23 --label reproduced
cmp work/reproduced_best.ir candidate/best_4x4.ir
"$py" work/check_profiles.py
bash work/verify.sh work/reproduced_best.ir
