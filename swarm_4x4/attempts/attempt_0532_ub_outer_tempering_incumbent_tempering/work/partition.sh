#!/usr/bin/env bash
set -eu
run() {
    local first=$1
    shift
    printf '%s %s\n' "first-$first" "$*" >> work/commands.log
    ../../.venv/bin/python -B work/window.py "$@" --first-balanced "$first" --workers 1 --output "work/first-$first.ir" > "work/first-$first.log" 2>&1
}
flex=(96 127 --flex 101 --flex 105 --flex 112 --flex 116 --flex 120 --flex 124 --balance --break-symmetry --cliques --seconds 45)
run 101 "${flex[@]}" &
run 105 "${flex[@]}" &
wait
run 112 "${flex[@]}" &
run 116 "${flex[@]}" &
wait
run 120 "${flex[@]}" &
run 124 "${flex[@]}" &
wait
