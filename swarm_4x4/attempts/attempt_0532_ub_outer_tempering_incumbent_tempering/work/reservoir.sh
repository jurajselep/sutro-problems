#!/usr/bin/env bash
set -eu
run() {
    local name=$1
    shift
    printf '%s %s\n' "$name" "$*" >> work/commands.log
    ../../.venv/bin/python -B work/window.py "$@" --output "work/$name.ir" > "work/$name.log" 2>&1
}
flex=(--flex 101 --flex 105 --flex 112 --flex 116 --flex 120 --flex 124 --balance)
outs=(--thaw 84 --thaw 89 --thaw 93 --thaw 97 --thaw 101 --thaw 105 --thaw 107 --thaw 112 --thaw 116 --thaw 120 --thaw 124 --thaw 126)
portal=(--thaw 86 --thaw 90 --thaw 94 --thaw -29 --thaw -2 --thaw -3 --thaw 74 --thaw 68)
run exit-reservoir 96 127 "${flex[@]}" "${outs[@]}" --seam tier --band 8 --radius 1 --cliques --threshold --seconds 55 &
run copy-reservoir 96 127 "${flex[@]}" "${portal[@]}" --seam tier --band 8 --radius 1 --cliques --seconds 55 &
run radius4 96 127 "${flex[@]}" --seam active --changes 4 --band 7 --radius 1 --cliques --seconds 55 &
run extend-left 94 127 "${flex[@]}" "${portal[@]}" --seam tier --band 8 --radius 1 --cliques --seconds 55 &
wait
