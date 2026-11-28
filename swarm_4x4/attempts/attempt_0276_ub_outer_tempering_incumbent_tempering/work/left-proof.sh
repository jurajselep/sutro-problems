#!/bin/bash
common=(--left 19 --right 50 --probing 0 --workers 1 --seconds 24)
bash work/run.sh left-proof-plain "${common[@]}" &
bash work/run.sh left-proof-tie "${common[@]}" --input work/tie-distance-4.ir --trees --preserve copies --tier-band 2 &
wait
