#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
g++ -O3 -march=native -std=c++20 work/search_bundles.cpp -o work/search_bundles
case "${1:-bundle_probe}" in
  bundle_probe) seed=6203; seconds=20; mode=3 ;;
  bundle_cooler) seed=6204; seconds=150; mode=2 ;;
  bundle_warmer) seed=6205; seconds=150; mode=3 ;;
esac
work/search_bundles work/frozen.ir "$seed" "${2:-$seconds}" "work/${1:-bundle_probe}" "$mode" | tee "work/${1:-bundle_probe}.log"
