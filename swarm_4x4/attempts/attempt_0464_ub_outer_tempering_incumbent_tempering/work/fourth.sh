#!/bin/bash
set -u
run() {
    name=$1
    shift
    ../../.venv/bin/python -B work/joint.py --workers 1 --cliques --output "work/$name.ir" "$@" > "work/$name.log" 2>&1
}
packets=(--packet 82,83,84 --packet 87,88,89 --packet 91,92,93 --packet 95,97 --packet 98,99,100,101 --packet 102,103,104,105 --packet 106,107 --packet 108,110,111,112)
run packet-interleave --left 80 --right 113 --band 40 "${packets[@]}" --seconds 65 --color tier --optimize &
run packet-reverse --left 80 --right 113 --band 40 "${packets[@]}" --before 96 80 --seconds 65 --color global --optimize &
run prefix-pairs --left 69 --right 113 --band 22 --rotate 99 100 98 --rotate 110 111 108 --before 99 96 --before 110 96 --pin-min 5 --seconds 55 --color tier --cap 671 --optimize &
run direct-a13-global --left 82 --right 133 --drop 86 --reroute 102 86 85 --reroute 113 86 85 --reroute 129 86 85 --band 12 --seconds 60 --color global --cap 670 --optimize &
wait
