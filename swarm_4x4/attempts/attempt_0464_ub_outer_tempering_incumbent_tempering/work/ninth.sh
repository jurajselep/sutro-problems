#!/bin/bash
set -u
export OPENBLAS_NUM_THREADS=1
run() {
    name=$1
    shift
    ../../.venv/bin/python -B work/joint.py --workers 1 --cliques --output "work/$name.ir" "$@" > "work/$name.log" 2>&1
}
run stage-a03 --left 80 --stage 81 -29 82 98 117 132 --band 12 --seconds 70 --color global --optimize &
run stage-a03-tail --left 95 --stage 96 -29 98 117 132 --band 8 --seconds 65 --color global --cap 667 --optimize &
run tie22-c12 --input work/fast-c22.ir --left 92 --right 120 --rotate 109 110 71 --band 8 --seconds 62 --color global --optimize &
run tie22-early-cut --input work/fast-c22.ir --prices work/fast-c22.ir --left 92 --right 128 --balanced 99 100 101 34 --before 99 97 --band 12 --seconds 70 --color global --optimize &
wait
