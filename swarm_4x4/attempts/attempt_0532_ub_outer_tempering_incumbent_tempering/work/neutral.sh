#!/usr/bin/env bash
set -eu
run() {
    local name=$1
    shift
    printf '%s %s\n' "$name" "$*" >> work/commands.log
    ../../.venv/bin/python -B work/window.py "$@" --workers 1 --output "work/$name.ir" > "work/$name.log" 2>&1
}
flex=(--flex 101 --flex 105 --flex 112 --flex 116 --flex 120 --flex 124 --balance)
run seam-neutral 96 127 "${flex[@]}" --cap 665 --seam active --changes 4 --different-seam 1 --radius 1 --band 7 --cliques --seconds 45 &
run seam-eight 96 127 "${flex[@]}" --seam active --changes 8 --different-seam 1 --radius 1 --band 7 --cliques --seconds 45 &
wait
run tail-neutral 96 137 "${flex[@]}" --flex 135 --cap 665 --seam active --changes 5 --different-seam 1 --radius 1 --band 8 --cliques --seconds 40 &
run tail-eight 96 137 "${flex[@]}" --flex 135 --seam active --changes 8 --different-seam 1 --radius 1 --band 8 --cliques --seconds 40 &
wait
