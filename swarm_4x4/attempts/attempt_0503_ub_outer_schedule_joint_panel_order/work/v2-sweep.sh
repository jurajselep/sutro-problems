#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
for chain in 131:132:129:128 131:132:128:129 131:129:132:128 131:129:128:132 131:128:132:129 131:128:129:132; do
 "$py" work/search_v2.py work/control.ir "work/split-$chain.ir" --windows 119:137,115:137,109:137 --chains "$chain" --limit 1700000 --cutoff 664 > "work/split-$chain.log" 2>&1 &
done
"$py" work/search_v2.py work/control.ir work/wider.ir --lengths 19,23,26,29,34,41 --step 2 --limit 360000 > work/wider.log 2>&1 &
"$py" work/search_v2.py work/control.ir work/band.ir --lengths 23,29,36,48,62 --step 3 --band 7 --limit 280000 --halo 2 --samples 4 --wide-halo > work/band.log 2>&1 &
for seed in 503 504 505; do
 "$py" work/search_v2.py work/control.ir "work/pareto-$seed.ir" --lengths 12,16,20,25,29 --step 2 --limit 175000 --cutoff 669 --weight 2 --seed "$seed" --index "$seed" > "work/pareto-$seed.log" 2>&1 &
done
wait
