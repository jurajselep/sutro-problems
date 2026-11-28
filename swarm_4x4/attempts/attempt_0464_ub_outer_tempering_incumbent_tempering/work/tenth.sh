#!/bin/bash
set -u
export OPENBLAS_NUM_THREADS=1
run() {
    name=$1
    shift
    ../../.venv/bin/python -B work/joint.py --workers 1 --cliques --output "work/$name.ir" "$@" > "work/$name.log" 2>&1
}
run a03-demote --left 80 --stage 81 -29 82 98 117 132 --force-tier 137 2 --band 14 --seconds 55 --color global --optimize &
run a03-isolate --left 80 --stage 81 -29 82 98 117 132 --force-tier 137 3 --band 14 --seconds 50 --color global --optimize &
run two-see-saw --input work/fast-c22.ir --left 88 --right 128 --before 112 106 --force-tier 97 3 --force-tier 112 2 --band 15 --seconds 55 --color global --optimize &
wait
