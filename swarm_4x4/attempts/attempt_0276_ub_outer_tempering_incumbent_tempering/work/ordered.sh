#!/bin/bash
set -u
common=(--left 19 --right 82 --workers 1 --probing 0)
bash work/run.sh ordered-copies "${common[@]}" --preserve copies --trees --promote 7 --seconds 40
bash work/run.sh ordered-arith "${common[@]}" --preserve arithmetic --routes --drop --seconds 35
bash work/run.sh ordered-arith-relay "${common[@]}" --preserve arithmetic --relay 1 --require-relay --relay-fanout 4 --color -1 1 2 --promote 6 --seconds 35
bash work/run.sh ordered-copies-lp "${common[@]}" --preserve copies --linearization 2 --trees --seconds 38
