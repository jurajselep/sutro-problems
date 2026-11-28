#!/bin/bash
set -u
export OPENBLAS_NUM_THREADS=1
export OMP_NUM_THREADS=1
run() {
    name=$1
    shift
    ../../.venv/bin/python -B work/joint.py --workers 1 --cliques --prices work/control.ir --output "work/$name.ir" "$@" > "work/$name.log" 2>&1
}
run priced-control --left 92 --right 113 --band 0 --seconds 12 --color global --cap 665 --optimize &
run priced-islands --left 69 --right 113 --move 69 70 71 72 73 74 95 96 97 98 99 100 101 102 103 104 105 106 107 108 109 110 111 112 --before 96 80 --band 44 --seconds 50 --color global --optimize &
run priced-tie --input work/fast-c02.ir --prices work/fast-c02.ir --left 87 --right 129 --band 10 --seconds 65 --color global --optimize &
run priced-cross --left 69 --right 113 --rotate 99 100 98 --rotate 110 111 108 --split 96 --cross 94 95 96 97 98 99 100 101 108 110 111 112 --band 20 --seconds 65 --color global --optimize &
wait
