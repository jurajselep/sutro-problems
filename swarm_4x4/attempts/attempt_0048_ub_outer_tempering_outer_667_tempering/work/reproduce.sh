#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
g++ -O3 -march=native -std=c++20 work/search_v1.cpp -o work/search_v1_replay
work/search_v1_replay work/seed_alt.ir 4803 "${1:-200}" work/replayed_4803 0
bash work/check_witness.sh work/replayed_4803.ir
