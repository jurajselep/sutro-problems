#!/usr/bin/env bash
set -eu
run() {
    local name=$1
    shift
    printf '%s %s\n' "$name" "$*" >> work/commands.log
    ../../.venv/bin/python -B work/window.py "$@" --output "work/$name.ir" > "work/$name.log" 2>&1
}
flex=(--flex 101 --flex 105 --flex 112 --flex 116 --flex 120 --flex 124 --balance)
run row-flip-a 96 127 "${flex[@]}" --band 9 --before 108,106 --cap 665 --seconds 25 --cliques &
run row-flip-b 96 127 "${flex[@]}" --band 9 --before 117,113 --cap 665 --seconds 25 --cliques &
run capture-early 96 127 "${flex[@]}" --band 9 --before 109,108 --cap 665 --seconds 25 --cliques &
run dual-flip 96 127 "${flex[@]}" --band 9 --before 108,106 --before 117,113 --cap 665 --seconds 25 --cliques &
wait
run row-flip-global 96 127 "${flex[@]}" --band 7 --before 108,106 --seam active --radius 1 --cap 665 --seconds 25 --cliques --threshold &
run capture-early-global 96 127 "${flex[@]}" --band 6 --before 109,108 --seam active --radius 1 --cap 666 --seconds 25 --cliques --threshold &
run tight-active 96 127 "${flex[@]}" --band 4 --seam active --radius 1 --seconds 25 --cliques --threshold &
run physical-tail-fixed 96 137 --band 8 --seconds 25 --cliques &
wait
