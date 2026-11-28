#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
seed=${1:-75}
read -r _ profile limit < <(awk -v seed="$seed" '$1 == seed {print}' work/run_config.tsv)
limit=${2:-$limit}
case "$profile" in
    13) source=tempering_v2.cpp ;;
    16) source=tempering_v3.cpp ;;
    *) source=tempering.cpp ;;
esac
g++ -O3 -march=native -std=c++20 "work/$source" -o work/tempering_replay
work/tempering_replay "$seed" "$limit" "work/replay_$seed" work/frozen.ir "$profile" |
    tee "work/replay_$seed.log"
