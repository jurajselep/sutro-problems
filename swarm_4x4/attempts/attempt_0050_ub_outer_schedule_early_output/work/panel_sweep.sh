#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
for run; do
    [[ ! -f work/improved.ir ]] || exit 0
    IFS=- read -r cut n order <<< "$run"
    f="work/panel${run}"
    work/panel 650 680 6 3 2 "$n" "$order" < "work/cut$cut.txt" > "$f.txt" 2> "$f.log"
    ../../.venv/bin/python work/joint.py check "$cut" work/base.ir "$f.txt" 1 > "$f.check" 2>&1
done
