#!/bin/bash
set -u
common=(--left 19 --right 82 --workers 1)
bash work/run.sh frontier-fixed "${common[@]}" --frontier 50 2 0 --band 14 --trees --routes --promote 7 --seconds 40
bash work/run.sh frontier-near "${common[@]}" --frontier 50 2 1 --band 14 --trees --routes --promote 7 --drop --seconds 50
bash work/run.sh frontier-capture "${common[@]}" --frontier 51 2 1 --band 14 --trees --routes --drop --relay 2 --require-relay --relay-fanout 2 --color -1 1 3 --promote 10 --seconds 65
