#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
python3 work/audit.py work/route-*-best.ir > work/route-check.jsonl
python3 work/audit.py work/restart-*-best.ir > work/restart-check.jsonl
python3 work/metrics.py > work/run_metrics.tsv
python3 work/summarize.py
if ! timeout 28s ../../.venv/bin/python work/pool-polish.py 26 route-incumbent         > work/route-incumbent-polish.jsonl; then
    printf '%s\n' 'route-incumbent polish interrupted' >> work/finalize.log
fi
python3 work/summarize.py
if ! timeout 24s ../../.venv/bin/python work/pool-polish.py 13         restart-incumbent restart-a-adjoint restart-b-adjoint > work/restart-polish.jsonl; then
    printf '%s\n' 'restart polish interrupted' >> work/finalize.log
fi
python3 work/summarize.py
python3 work/select.py
python3 work/summarize.py
