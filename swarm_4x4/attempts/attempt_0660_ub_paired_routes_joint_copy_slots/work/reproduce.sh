#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
py=../../.venv/bin/python
g++ -O3 -std=c++17 -shared -fPIC -Wall -Wextra work/packing.cpp -o work/packing.so
"$py" work/test_packing.py
"$py" work/probe.py --limit 4 --shortlist 4 > work/pilot.log
"$py" work/probe.py --mode packed --limit 8 > work/packed-pilot.log
for mode in packed retimed early; do
    "$py" work/probe.py --mode "$mode" --shortlist 24 > "work/$mode-full.log"
done
for mode in packed retimed; do
    "$py" work/probe.py --mode "$mode" --transpose --shortlist 32 > "work/$mode-transpose.log"
done
for cycle in 1 2; do
    for mode in packed retimed; do
        "$py" work/probe.py --mode "$mode" --cycle "$cycle" --shortlist 28 > "work/$mode-cycle$cycle.log"
    done
done
"$py" work/search.py --seeds work/retimed.ir work/packed.ir --steps 700 --label search-pilot > work/search-pilot.log
"$py" work/search.py --seeds work/search-pilot.ir work/retimed.ir work/packed.ir work/retimed-transpose-seeds.json work/packed-transpose-seeds.json --steps 3800 --limit 20 --pool 60 --baseline 727 --label relocations > work/relocations.log
"$py" work/shorten.py --seeds work/search-pilot.ir work/retimed.ir work/packed.ir work/retimed-transpose-seeds.json --seed-limit 12 > work/bypass.log
"$py" work/aliases.py --seeds work/relocations.ir work/bypass.ir work/relocations-seeds.json --up-to 3 --seed-limit 10 > work/aliases.log
"$py" work/search.py --seeds work/relocations.ir work/bypass.ir work/relocations-seeds.json --corridor --steps 5200 --limit 16 --pool 60 --baseline 718 --label corridor > work/corridor.log
"$py" work/reassociate.py --seeds work/relocations.ir work/relocations-seeds.json --rounds 4 > work/reassociate.log
bash work/check.sh candidate/best_4x4.ir
