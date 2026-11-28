#!/bin/bash
set -u
common=(--left 19 --right 82 --workers 1 --probing 0 --trees --band 10 --tier-band 2 --promote 5)
for seed in tie-lowband tie-distance-3; do
    bash work/run.sh "staged-first-$seed" "${common[@]}" --input "work/$seed.ir" --active 19 50 --seconds 18
    bash work/run.sh "staged-second-$seed" "${common[@]}" --input "work/$seed.ir" --active 50 82 --seconds 18
done
