#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python=../../.venv/bin/python
"$python" work/make_epoch_control.py
"$python" work/epoch_ports.py work/epoch_mixed.ir --cuts 7 --tiers 1 4 9 16 25 --mode blocks
"$python" work/epoch_ports.py work/epoch_cancel.ir --cuts 3 --tiers 4 --mode blocks
for ranks in 6 8; do
    "$python" work/epoch_ports.py work/epoch_mixed.ir --cuts 7 --tiers 4 --mode blocks --block-ranks "$ranks"
done
"$python" work/epoch_ports.py ../attempt_0264*/work/one_cheap_rank*.ir --cuts 15 --mode blocks
bash work/check.sh
