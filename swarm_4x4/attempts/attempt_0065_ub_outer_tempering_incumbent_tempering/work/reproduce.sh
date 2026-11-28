#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
seed=${1:-65}
read -r configured_seed driver mode limit < <(awk -v seed="$seed" '$1 == seed {print}' work/run_config.tsv)
limit=${2:-$limit}
prefix="work/replay_${configured_seed}"
if [[ "$driver" == tempering ]]; then
    g++ -O3 -march=native -std=c++20 work/tempering.cpp -o work/tempering_replay
    work/tempering_replay "$seed" "$limit" "$prefix" work/frozen.ir "$mode" | tee "$prefix.log"
else
    g++ -O3 -march=native -std=c++20 work/search_paired.cpp -o work/search_replay
    work/search_replay work/frozen.ir "$seed" "$limit" "$prefix" "$mode" | tee "$prefix.log"
fi
