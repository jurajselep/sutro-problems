#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
g++ -O3 -march=native -std=c++20 work/search_frontier.cpp -o work/search_frontier
case "${1:-frontier_cooler}" in
  frontier_cooler) seed=6206; mode=2 ;;
  frontier_warmer) seed=6207; mode=3 ;;
esac
work/search_frontier work/frozen.ir "$seed" "${2:-115}" "work/${1:-frontier_cooler}" "$mode" | tee "work/${1:-frontier_cooler}.log"
