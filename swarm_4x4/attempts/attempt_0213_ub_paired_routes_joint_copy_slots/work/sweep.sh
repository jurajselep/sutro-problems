#!/usr/bin/env bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
for a in 7 11 15 28 29 30 31; do
    for b in 7 11 15 28 29 30 31; do
        if [[ $a == "$b" ]]; then continue; fi
        log=work/pair_${a}_${b}.log
        ../../.venv/bin/python work/paired_price.py --roots "$a" "$b" --cap 664 --limit 80 --radius 28 --other-max 2 --label "pair_${a}_${b}" > "$log"
        printf '%s %s ' "$a" "$b"
        tail -2 "$log" | tr '\n' ' '
        printf '\n'
    done
done
