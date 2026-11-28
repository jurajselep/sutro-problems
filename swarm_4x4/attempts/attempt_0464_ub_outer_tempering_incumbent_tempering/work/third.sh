#!/bin/bash
set -u
run() {
    name=$1
    shift
    ../../.venv/bin/python -B work/joint.py --workers 1 --cliques --output "work/$name.ir" "$@" > "work/$name.log" 2>&1
}
run early-c02 --left 69 --right 113 --rotate 99 100 98 --band 17 --seconds 44 --color global --optimize &
run early-c22 --left 69 --right 113 --rotate 110 111 108 --band 19 --seconds 44 --color global --optimize &
run early-seam --left 69 --right 113 --rotate 99 100 98 --rotate 110 111 108 --band 23 --seconds 60 --color global --optimize &
run paired-pockets --left 69 --right 113 --move 69 70 71 72 73 74 80 82 83 84 85 86 87 88 89 90 91 92 93 94 95 96 97 98 99 100 101 102 103 104 105 106 107 108 109 110 111 112 --rotate 99 100 98 --rotate 110 111 108 --band 40 --seconds 60 --color tier --optimize &
wait
