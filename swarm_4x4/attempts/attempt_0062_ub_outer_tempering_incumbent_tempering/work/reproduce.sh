#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
g++ -O3 -march=native -std=c++20 work/search.cpp -o work/search
case "${1:-probe}" in
  probe) seed=62; seconds=10; mode=3 ;;
  cooler) seed=6201; seconds=225; mode=2 ;;
  warmer) seed=6202; seconds=225; mode=3 ;;
esac
work/search work/frozen.ir "$seed" "${2:-$seconds}" "work/${1:-probe}" "$mode" | tee "work/${1:-probe}.log"
