#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python=../../.venv/bin/python
"$python" work/alternating.py probe
"$python" work/alternating.py handoff
"$python" work/shadow.py work/probe.ir work/handoff.ir
bash work/check.sh work/handoff.ir work/check_handoff
bash work/check.sh work/handoff_shadow.ir work/check_shadow
cmp work/control.ir candidate/best_4x4.ir
