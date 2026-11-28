#!/bin/bash
set -u
run() {
    name=$1
    shift
    ../../.venv/bin/python -B work/joint.py --workers 1 --cliques --output "work/$name.ir" "$@" > "work/$name.log" 2>&1
}
# Keep the upper tiers' incumbent owners and free the low-tier families at both pockets.
moves=(--left 69 --right 113 --move 69 70 71 72 73 74 80 82 83 84 85 86 87 88 89 90 91 92 93 94 95 96 97 98 99 100 101 102 103 104 105 106 107 108 109 110 111 112)
run fast-c02 --left 92 --right 113 --rotate 99 100 34 --band 8 --seconds 30 --color global --cap 667 --optimize &
run two-pockets-staged "${moves[@]}" --split 96 --cross 85 86 90 94 95 96 97 98 99 100 101 108 110 111 112 --before 96 85 --band 20 --seconds 48 --color tier --pin-min 4 --optimize &
run fast-c22 --left 96 --right 128 --rotate 110 111 32 --band 8 --seconds 40 --color global --cap 667 --optimize &
run two-pockets-sparse "${moves[@]}" --split 96 --cross 96 99 100 110 111 --rotate 99 100 98 --rotate 110 111 108 --band 20 --seconds 48 --color tier --pin-min 4 --optimize &
wait
