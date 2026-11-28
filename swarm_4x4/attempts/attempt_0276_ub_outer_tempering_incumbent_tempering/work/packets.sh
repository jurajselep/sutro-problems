#!/bin/bash
set -u
group=(--blocks 19 31 37 43 --blocks 50 63 69 75)
common=(--left 19 --right 82 --workers 1)
bash work/run.sh packet-cross "${common[@]}" "${group[@]}" --edge 50 43 --edge 37 50 --band 18 --trees --routes --promote 7 --seconds 35
bash work/run.sh packet-neutral "${common[@]}" "${group[@]}" --edge 50 48 --edge 43 50 --band 14 --trees --routes --cap 665 --seconds 25
bash work/run.sh packet-b1 "${common[@]}" "${group[@]}" --relay 1 --require-relay --relay-fanout 2 --color -1 1 2 --band 16 --promote 7 --seconds 35
bash work/run.sh packet-permute "${common[@]}" "${group[@]}" --band 26 --trees --routes --promote 7 --seconds 65
