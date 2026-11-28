#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for attempt in 0443 0454 0468 0481 0503 0519 0531; do
    path=(../attempt_"$attempt"_*/candidate/best_4x4.ir)
    [[ -f "${path[0]}" ]] || continue
    SEPARATOR_CONTROL="${path[0]}" ../../.venv/bin/python work/lateral_flex.py 664 6 12 \
        --count 55 --seconds 1 --label "$attempt-" > "work/archive-$attempt.log"
done
