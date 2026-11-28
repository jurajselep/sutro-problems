#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
export PATH="$HOME/.elan/bin:$PATH"
tile=${1:-0}
proposal=${2:-candidate/best_4x4.ir}
audit=(../attempt_0084*/work/audit.py)
check=(../attempt_0075*/work/check_witness.sh)
../../.venv/bin/python "${audit[0]}" "$tile" "$proposal"
bash "${check[0]}" "$proposal"
