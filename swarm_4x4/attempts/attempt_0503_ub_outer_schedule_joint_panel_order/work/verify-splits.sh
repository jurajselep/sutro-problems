#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
for chain in 131:132:129:128 131:132:128:129 131:129:132:128 131:129:128:132 131:128:132:129 131:128:129:132; do
 SUTRO_DP_BINARY=frontier_v4_23 "$py" work/search.py work/control.ir "work/split23-$chain.ir" --windows 119:137,115:137,109:137 --chains "$chain" --limit 650000 --cutoff 664 > "work/split23-$chain.log" 2>&1 &
 "$py" work/search.py work/control.ir "work/split-in-$chain.ir" --windows 119:137,115:137,109:137 --chains "$chain" --halo -1 --radius 1 --max-moves 3 --limit 650000 --cutoff 664 > "work/split-in-$chain.log" 2>&1 &
done
wait
