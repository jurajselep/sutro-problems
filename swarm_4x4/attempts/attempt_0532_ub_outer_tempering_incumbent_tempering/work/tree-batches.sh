#!/usr/bin/env bash
set -eu
py=../../.venv/bin/python
run() {
    local name=$1
    shift
    printf '%s %s\n' "$name" "$*" >> work/commands.log
    "$py" -B work/window.py "$@" --output "work/$name.ir" > "work/$name.log" 2>&1
}
flex=(--flex 101 --flex 105 --flex 112 --flex 116 --flex 120 --flex 124 --balance)
run physical-wide-tree 96 127 "${flex[@]}" --seconds 50 --threshold &
run tier-wide-tree 96 127 "${flex[@]}" --seam tier --seconds 50 &
run active-short-tree 96 127 "${flex[@]}" --seam active --band 6 --radius 1 --seconds 50 &
run physical-tail-tree 96 137 "${flex[@]}" --flex 135 --band 10 --seconds 50 &
wait
run active-tail-tree 96 137 "${flex[@]}" --flex 135 --seam active --band 8 --radius 1 --seconds 50 &
run tier-tail-tree 96 137 "${flex[@]}" --flex 135 --seam tier --band 8 --seconds 50 &
run physical-cross-tree 96 127 "${flex[@]}" --before 109,106 --seconds 40 &
run physical-invert-tree 96 127 "${flex[@]}" --before 125,106 --seconds 40 &
wait
