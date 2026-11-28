#!/bin/bash
set -u
common=(--workers 1 --probing 0 --trees --routes)
for seed in control tie-lowband; do
    bash work/run.sh "split-left-$seed" "${common[@]}" --input "work/$seed.ir" --left 19 --right 50 --drop --seconds 25
    bash work/run.sh "split-right-$seed" "${common[@]}" --input "work/$seed.ir" --left 50 --right 82 --drop --seconds 25
done
