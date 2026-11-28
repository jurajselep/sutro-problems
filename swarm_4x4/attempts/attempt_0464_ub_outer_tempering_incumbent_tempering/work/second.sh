#!/bin/bash
set -u
run() {
    name=$1
    shift
    ../../.venv/bin/python -B work/joint.py --workers 1 --output "work/$name.ir" "$@" > "work/$name.log" 2>&1
}
run fixed-control --left 69 --band 0 --seconds 12 --color global --cap 665 --optimize &
run early-pairs --left 69 --rotate 99 100 98 --rotate 110 111 108 --band 18 --seconds 56 --color tier --optimize &
run direct-a13 --left 82 --drop 86 --reroute 102 86 85 --reroute 113 86 85 --reroute 129 86 85 --band 8 --seconds 50 --color tier --optimize &
run cheap-seam --left 69 --split 97 --cross 96 97 98 99 100 101 108 110 111 112 --band 10 --seconds 45 --color tier --pin-min 4 --optimize &
wait
