#!/bin/bash
set -eu
cd "$(dirname "$0")"
g++ -std=c++20 -O3 -march=native search.cpp -o restart &
compiler=$!
g++ -std=c++20 -O3 -march=native tempering.cpp -o temper
wait "$compiler"
./restart seed.ir 55031 140 cool 0 > cool.log 2>&1 &
cool=$!
./restart seed.ir 737551 140 hot 3 > hot.log 2>&1 &
hot=$!
./temper 55037 140 pt seed.ir seed-alternate.ir seed-dual.ir > pt.log 2>&1 &
pt=$!
rc=0
for pid in "$cool" "$hot" "$pt"; do wait "$pid" || rc=1; done
exit "$rc"
