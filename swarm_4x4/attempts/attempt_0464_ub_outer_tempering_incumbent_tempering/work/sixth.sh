#!/bin/bash
set -u
run() {
    name=$1
    shift
    ../../.venv/bin/python -B work/joint.py --input work/fast-c02.ir --workers 1 --cliques --output "work/$name.ir" "$@" > "work/$name.log" 2>&1
}
run tie-last-reader --left 92 --right 127 --move 96 97 98 99 100 101 102 103 104 105 106 107 108 109 110 111 112 113 114 115 116 117 118 119 120 121 122 123 124 125 126 --band 16 --before 110 108 --seconds 70 --color global --optimize &
run tie-c22 --left 92 --right 128 --rotate 109 111 32 --band 12 --seconds 70 --color global --optimize &
run tie-swap-cols --left 94 --right 128 --packet 98,99,100,101 --packet 102,103,104,105 --packet 106,107 --packet 108,109,111,112 --packet 113,114,115,116 --packet 117,118,119,120 --packet 121,122,123,124 --packet 125,126 --before 110 97 --band 30 --seconds 70 --color tier --optimize &
run tie-relay-source --left 84 --right 133 --reroute 87 85 86 --band 13 --seconds 70 --color global --cap 667 --optimize &
wait
