#!/bin/bash
set -u
common=(--left 19 --right 82 --workers 1)
bash work/run.sh tie-lowband "${common[@]}" --trees --band 5 --tier-band 2 --different-tier 1 --cap 665 --seconds 22
if test -f work/tie-lowband.ir; then
    bash work/run.sh shifted-seed "${common[@]}" --input work/tie-lowband.ir --trees --routes --band 9 --tier-band 2 --promote 7 --seconds 28
fi
bash work/run.sh active-hinge "${common[@]}" --trees --routes --active 36 64 --band 14 --promote 6 --seconds 24
bash work/run.sh active-relay "${common[@]}" --trees --active 20 50 --band 14 --relay 1 --require-relay --relay-fanout 4 --color -1 1 2 --promote 5 --seconds 28
bash work/run.sh active-reduce "${common[@]}" --trees --active 43 63 --band 12 --color 46 2 3 --promote 5 --seconds 24
