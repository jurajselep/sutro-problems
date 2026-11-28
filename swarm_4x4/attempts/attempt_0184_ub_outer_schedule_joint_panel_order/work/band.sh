#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
anchor=$1
label=$2
exe=../../.venv/bin/python
for panel in 2,6,10,14 1,5,9,13 1,2,5,6,9,10 1,2,5,6,9,10,13,14 3,7,11,15 0,4,8,12; do
    for span in 6 14; do
        for tags in '' 'A,1,3;B,3,1;B,3,2'; do
            kind=fixed
            if [[ -n "$tags" ]]; then kind=free; fi
            echo "$anchor $panel $span $kind"
            timeout 7s "$exe" work/tier_forest.py --anchor "$anchor" --panel "$panel" \
                --extra-sem "$tags" --span "$span" --width 8000 --cutoff 664 \
                --prefix "band_${label}_${panel}_${span}_${kind}" || echo "unfinished $?"
        done
    done
done
