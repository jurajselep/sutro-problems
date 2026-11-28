#!/bin/bash
set -u
run() {
    name=$1
    shift
    ../../.venv/bin/python -B work/joint.py --workers 1 --cliques --output "work/$name.ir" "$@" > "work/$name.log" 2>&1
}
run balanced-c02 --left 82 --right 113 --balanced 99 100 101 34 --before 99 96 --band 12 --seconds 50 --color global --cap 667 --optimize &
run balanced-c22 --left 82 --right 116 --balanced 110 111 112 32 --before 110 96 --band 21 --seconds 50 --color tier --cap 667 --optimize &
run balanced-both --left 82 --right 117 --balanced 99 100 101 34 --balanced 110 111 112 32 --before 99 96 --before 110 96 --band 21 --seconds 62 --color global --optimize &
run balanced-both-late --left 92 --right 115 --balanced 99 100 101 70 --balanced 110 111 112 72 --band 10 --seconds 62 --color global --cap 667 --optimize &
wait
