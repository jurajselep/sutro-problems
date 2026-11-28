#!/bin/bash
set -u
export OPENBLAS_NUM_THREADS=1
run() {
    name=$1
    shift
    ../../.venv/bin/python -B work/joint.py --workers 1 --cliques --output "work/$name.ir" "$@" > "work/$name.log" 2>&1
}
run physical-c02 --left 92 --right 113 --rotate 99 100 34 --band 9 --seconds 38 --color boundary --optimize &
run physical-c22 --left 96 --right 128 --rotate 110 111 32 --band 8 --seconds 38 --color boundary --optimize &
run priced-island-pairs --left 69 --right 113 --move 69 70 71 72 73 74 95 96 97 98 99 100 101 102 103 104 105 106 107 108 109 110 111 112 --rotate 99 100 98 --rotate 110 111 108 --before 99 80 --before 110 80 --prices work/control.ir --band 44 --seconds 40 --color global --optimize &
wait
