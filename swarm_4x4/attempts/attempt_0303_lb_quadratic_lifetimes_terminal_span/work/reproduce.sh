#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -B work/make_mixed.py
controls=(work/{mixed,a_rank_two,b_rank_two,mixed_recomputed}.ir)
python3 -B work/mixed_ports.py candidate/best_4x4.ir ../attempt_0125*/work/best_r25.ir \
  ../attempt_0277*/work/triple.ir ../attempt_0084*/work/sym_*.ir \
  ../attempt_0291*/work/*.ir "${controls[@]}" >work/probe.log
python3 -B work/path_probe.py candidate/best_4x4.ir "${controls[@]}" >work/paths.log
python3 -B ../attempt_0225*/work/frontier_summary.py >work/frontier.log
bash work/check.sh >work/final_check.log 2>&1
