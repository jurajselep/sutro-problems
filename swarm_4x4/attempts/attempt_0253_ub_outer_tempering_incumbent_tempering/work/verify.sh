#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
proposal=${1:-candidate/best_4x4.ir}
audit=(../attempt_0084*/work/audit.py)
checker=(../attempt_0075*/work/check_witness.sh)
../../.venv/bin/python "${audit[0]}" "${2:-0}" "$proposal"
bash "${checker[0]}" "$proposal"
