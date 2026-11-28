#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python=../../.venv/bin/python
strassen=(../attempt_0084*/work/strassen0_8402.ir)
"$python" work/make_image_control.py
"$python" work/image_ports.py work/image_carry_high.ir work/image_carry_cheap.ir --cuts 15 --tiers 4 16 25
"$python" work/image_ports.py "${strassen[@]}" --cuts 1 3 7 --tiers 4
"$python" work/image_ports.py "${strassen[@]}" --cuts 1 3 7 --tiers 4 --mode epoch --ranks 6
"$python" work/image_ports.py "${strassen[@]}" --cuts 1 3 7 --tiers 4 --mode joint --ranks 6
"$python" work/image_ports.py "${strassen[@]}" --cuts 1 3 7 --tiers 4 --ranks 4
"$python" work/joint_cuts.py "${strassen[@]}" --cuts 1 3 7 --tiers 4
"$python" work/recolor.py work/image_carry_high.ir work/image_carry_cheap.ir "${strassen[@]}"
"$python" work/joint_cuts.py work/strassen0_8402_colored.ir --cuts 1 3 7 --tiers 4
bash work/check.sh
