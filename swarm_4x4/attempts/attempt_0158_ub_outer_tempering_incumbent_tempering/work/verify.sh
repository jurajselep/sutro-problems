#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
proposal=${1:-candidate/best_4x4.ir}
tile=${2:-0}
audit=(../attempt_0084*/work/audit.py)
checker=(../attempt_0075*/work/check_witness.sh)
../../.venv/bin/python "${audit[0]}" "$tile" "$proposal"
bash "${checker[0]}" "$proposal"
