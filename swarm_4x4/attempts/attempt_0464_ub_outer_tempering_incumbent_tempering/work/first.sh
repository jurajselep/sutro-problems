#!/bin/bash
set -u
run() {
    name=$1
    shift
    ../../.venv/bin/python -B work/joint.py --output "work/$name.ir" "$@" > "work/$name.log" 2>&1
}
run seam-packed --left 82 --split 97 --cross 96 97 98 99 100 101 108 110 111 112 --band 14 --seconds 45 --color tier --optimize &
run seam-reverse --left 82 --split 97 --cross 96 97 98 99 100 101 108 110 111 112 --cross-only 96 97 --band 15 --seconds 45 --color global --optimize &
run two-rotation --left 82 --rotate 99 100 34 --rotate 110 111 32 --band 8 --seconds 45 --color tier --optimize &
wait
