#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
py=../../.venv/bin/python
mkdir -p work/gap
for pair in '30 29' '30 31' '29 28' '30 28' '14 27' '26 27' '24 25' '20 22' '22 21' '31 29' '11 15' '5 9' '13 19' '17 18' '6 10' '23 22'; do
    read -r a b <<< "$pair"
    printf '%s\n' "$pair"
    "$py" work/gap_route.py "work/gap/${a}_${b}.ir" --owners "$a" "$b" --lead 12 --band 6 --move 77 78 79 80 81 83 84 --invert 77 80 --distinct --cap 665 --seconds 6
done
