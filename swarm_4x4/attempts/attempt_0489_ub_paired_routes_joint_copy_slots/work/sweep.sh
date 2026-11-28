#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
py=../../.venv/bin/python

"$py" work/twist.py --label pilot_replay
"$py" work/twist.py --full --strict --all-gaps --routes --label strict_fast
"$py" work/twist.py --fibers --strict --label fiber
"$py" work/twist.py --irreducible --all-gaps --routes --label generators
"$py" work/routes.py primitive --release-unchanged
"$py" work/routes.py fiber --release-unchanged
"$py" work/compose.py
