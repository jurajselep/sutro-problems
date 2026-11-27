#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
cut=$1
shift
for i; do
    [[ ! -f work/improved.ir ]] || exit 0
    seed="work/alt${cut}_${i}"
    label="work/sweep${cut}_${i}"
    if [[ -f "$seed.cut" ]]; then
        work/beam 3200 675 $((4+i%4)) 3 2 < "$seed.cut" > "$label.txt" 2> "$label.log"
        ../../.venv/bin/python work/joint.py check "$cut" "$seed.ir" "$label.txt" 1 > "$label.check" 2>&1
    fi
done
