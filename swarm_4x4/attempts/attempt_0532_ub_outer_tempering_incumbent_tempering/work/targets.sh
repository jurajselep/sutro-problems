#!/usr/bin/env bash
set -eu
run() {
    local name=$1
    shift
    printf '%s %s\n' "$name" "$*" >> work/commands.log
    ../../.venv/bin/python -B work/window.py "$@" --workers 1 --output "work/$name.ir" > "work/$name.log" 2>&1
}
flex=(--flex 101 --flex 105 --flex 112 --flex 116 --flex 120 --flex 124 --balance)
out=(--thaw 84 --thaw 89 --thaw 93 --thaw 97 --thaw 101 --thaw 105 --thaw 107 --thaw 112 --thaw 116 --thaw 120 --thaw 124 --thaw 126)
run cheaper-c12 96 137 "${flex[@]}" "${out[@]}" --flex 135 --force-tier 105,3 --seam tier --band 8 --radius 1 --cliques --threshold --seconds 25 &
run cheaper-c22 96 137 "${flex[@]}" "${out[@]}" --flex 135 --force-tier 112,3 --seam tier --band 8 --radius 1 --cliques --threshold --seconds 25 &
wait
run cheaper-a03 96 137 "${flex[@]}" "${out[@]}" --flex 135 --thaw 86 --force-tier=-29,3 --seam tier --band 8 --radius 1 --cliques --threshold --seconds 25 &
run cheaper-a13 96 137 "${flex[@]}" "${out[@]}" --flex 135 --force-tier=86,2 --thaw 90 --thaw 94 --seam tier --band 8 --radius 1 --cliques --threshold --seconds 25 &
wait
run cheaper-b32 96 127 "${flex[@]}" --force-tier=96,1 --seam tier --band 10 --cliques --threshold --seconds 25 &
run cheaper-b31 96 127 "${flex[@]}" --force-tier=109,1 --seam tier --band 10 --cliques --threshold --seconds 25 &
wait
