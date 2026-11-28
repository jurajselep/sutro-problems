#!/bin/bash
common=(--left 19 --right 82 --active 19 53 --band 14 --tier-band 2 --trees --routes --probing 0 --workers 1)
bash work/run.sh last-gap-three "${common[@]}" --input work/tie-distance-3.ir --drop --promote 7 --seconds 32 &
bash work/run.sh last-gap-four "${common[@]}" --input work/tie-distance-4.ir --relay 1 --require-relay --relay-fanout 3 --color -1 1 2 --promote 8 --seconds 32 &
wait
