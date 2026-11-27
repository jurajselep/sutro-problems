#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
export TMPDIR="$PWD/work/tmp"
py=../../.venv/bin/python

for program in topology topology_wide topology_full; do
    g++ -std=c++20 -O3 -Wall -Wextra -o "work/$program" "work/$program.cpp"
done
"$py" work/topology.py --prepare
work/topology 668 32 1 < work/layout0.data > work/pairs.raw 2>work/pairs.scan
sort -n -T work work/pairs.raw > work/pairs.txt
"$py" work/topology.py --time .7 --shortlist work/pairs.txt > work/recolor.log
bash work/check_witness.sh work/pairs.ir > work/lean_check.log
work/topology_wide 667 180 < work/layout0.data > work/wide.raw 2>work/wide.scan
sort -n -T work work/wide.raw > work/wide.txt
"$py" work/topology.py --cutoff 667 --time .5 --shortlist work/wide.txt > work/wide.log
work/topology_full 667 1 < work/layout0.data > work/full.raw 2>work/full.scan
sort -n -T work work/full.raw > work/full.txt
"$py" work/topology.py --cutoff 667 --time .5 --shortlist work/full.txt > work/full.log
