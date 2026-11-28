#!/bin/bash
set -u
common=(--left 19 --right 82 --workers 1 --probing 0 --trees)
for distance in 2 3 4; do
    tag="tie-distance-$distance"
    bash work/run.sh "$tag" "${common[@]}" --band 6 --tier-band 2 --different-tier "$distance" --cap 665 --seconds 15
    if test -f "work/$tag.ir"; then
        bash work/run.sh "replay-$distance" "${common[@]}" --input "work/$tag.ir" --band 7 --tier-band 2 --routes --drop --promote 5 --seconds 15
    fi
done
bash work/run.sh tier1-hinge "${common[@]}" --band 8 --tier-band 2 --color 45 1 1 --promote 4 --seconds 18
