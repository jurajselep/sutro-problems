#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
"$py" work/search_v3.py work/control.ir work/adjacent.ir --lengths 10,15,19,23,28 --step 2 --limit 280000 --halo -1 --radius 1 --max-moves 4 > work/adjacent.log 2>&1 &
"$py" work/search_v3.py work/control.ir work/adjacent-wide.ir --lengths 12,18,22,27,35 --step 3 --limit 360000 --halo -1 --wide-halo --radius 1 --max-moves 3 > work/adjacent-wide.log 2>&1 &
"$py" work/search_v3.py work/control.ir work/adjacent-band.ir --lengths 25,37,48,62 --step 2 --limit 340000 --halo -1 --radius 1 --max-moves 3 --band 7 > work/adjacent-band.log 2>&1 &
for id in 0453 0467 0479; do
 p=$(echo ../attempt_${id}*/candidate/best_4x4.ir)
 "$py" work/search_v3.py "$p" "work/adjacent-$id.ir" --lengths 14,20,26,33 --step 2 --limit 280000 --halo -1 --radius 1 --max-moves 4 > "work/adjacent-$id.log" 2>&1 &
done
wait
