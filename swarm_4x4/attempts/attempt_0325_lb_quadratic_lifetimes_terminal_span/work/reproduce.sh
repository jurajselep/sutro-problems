#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python=../../.venv/bin/python
cancel=(../attempt_0250_*/work/cancel_live_carries.ir)
controls=(../attempt_0277*/work/triple.ir ../attempt_0056_*/work/mixed_control.ir
          ../attempt_0112_*/work/best_r25.ir ../attempt_0264*/work/one_cheap_rank*.ir)
"$python" work/terminal_profile.py candidate/best_4x4.ir "${controls[@]}" > work/terminal_profile.log
"$python" work/tagged_ports.py candidate/best_4x4.ir > work/tagged_ports.log
"$python" work/tagged_ports.py "${cancel[0]}" "${controls[@]}" --cuts $(seq 1 15) \
  > work/tagged_controls.log
"$python" work/mixed_rank_control.py "${cancel[0]}" work/mixed_rank_cancel.ir
"$python" work/tagged_ports.py work/mixed_rank_cancel.ir --cuts 7 8 9 > work/mixed_rank.log
for feature in rank bits both; do
  "$python" work/tagged_ports.py "${cancel[0]}" --cuts 7 --feature "$feature"
done > work/tagged_ablation.log
{
  for ranks in 6 8 '6 8'; do
    echo "fingerprint ranks $ranks"
    "$python" work/tagged_ports.py work/mixed_rank_cancel.ir --cuts 7 --ranks $ranks
  done
} > work/mixed_rank_ablation.log
"$python" work/project_frontier.py > work/conditional_frontier.log
bash work/check.sh > work/lean.log
