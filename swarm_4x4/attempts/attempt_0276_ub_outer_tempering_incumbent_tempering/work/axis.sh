#!/bin/bash
set -u
common=(--left 19 --right 82 --workers 1 --trees)
bash work/run.sh axis-k1 "${common[@]}" --axis 19 50 1 5 9 13 --blocks 50 63 69 75 --relay 1 --require-relay --relay-fanout 3 --color -1 1 2 --promote 12 --band 29 --seconds 40
bash work/run.sh axis-k2 "${common[@]}" --axis 50 82 2 6 10 14 --blocks 19 31 37 43 --relay 2 --require-relay --relay-fanout 3 --color -1 1 2 --promote 12 --band 29 --seconds 40
bash work/run.sh axis-both "${common[@]}" --axis 19 50 1 5 9 13 --axis 50 82 2 6 10 14 --promote 16 --band 33 --seconds 40
