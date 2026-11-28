#!/usr/bin/env bash
set -eu
py=../../.venv/bin/python
run() {
    local name=$1
    shift
    printf '%s %s\n' "$name" "$*" >> work/commands.log
    "$py" -B work/window.py "$@" --output "work/$name.ir" > "work/$name.log" 2>&1
}
flex=(--flex 101 --flex 105 --flex 112 --flex 116 --flex 120 --flex 124)
run physical-all 96 127 "${flex[@]}" --seconds 45 &
run tier-all 96 127 "${flex[@]}" --seam tier --seconds 45 &
run active-narrow 96 127 "${flex[@]}" --seam active --band 5 --radius 1 --seconds 45 &
run physical-tail 96 137 "${flex[@]}" --flex 135 --band 12 --seconds 45 &
wait
run active-all 96 127 "${flex[@]}" --seam active --radius 1 --band 12 --seconds 45 &
run tier-tail 96 137 "${flex[@]}" --flex 135 --band 12 --seam tier --seconds 45 &
run active-tail 96 137 "${flex[@]}" --flex 135 --band 8 --seam active --radius 1 --seconds 45 &
run physical-free 96 137 --seconds 45 &
wait
