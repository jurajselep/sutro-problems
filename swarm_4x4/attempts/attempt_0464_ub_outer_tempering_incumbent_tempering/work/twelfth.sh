#!/bin/bash
set -u
export OPENBLAS_NUM_THREADS=1
run() {
    name=$1
    shift
    ../../.venv/bin/python -B work/joint.py --workers 1 --cliques --output "work/$name.ir" "$@" > "work/$name.log" 2>&1
}
run staged-seed-cross --input work/stagesweep-82-132-81.ir --prices work/stagesweep-82-132-81.ir --left 78 --right 118 --cap 666 --band 12 --seconds 37 --color global --optimize &
run staged-seed-exit --input work/stagesweep-82-132-82.ir --left 95 --right 138 --cap 666 --band 10 --seconds 37 --color global --optimize &
wait
