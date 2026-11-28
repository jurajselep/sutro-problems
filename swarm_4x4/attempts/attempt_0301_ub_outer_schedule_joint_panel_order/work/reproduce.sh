#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py="$(realpath ../../.venv/bin/python)"
for mode in pilot full windows handoff barrier; do
    "$py" work/exchange.py "$mode" > "work/$mode.log"
done
"$py" work/resolve.py windows handoff > work/resolve.log
"$py" work/price_check.py windows handoff > work/price_check.log
"$py" work/audit.py work/full_best.txt work/windows_best.txt work/handoff_best.txt > work/audit.log
bash work/verify.sh work/full_best.ir > work/verify_full.log
bash work/verify.sh work/windows_best.ir > work/verify_windows.log
bash work/verify.sh work/handoff_best.ir > work/verify_handoff.log
bash work/verify.sh work/handoff_matched.ir > work/verify_matched.log
