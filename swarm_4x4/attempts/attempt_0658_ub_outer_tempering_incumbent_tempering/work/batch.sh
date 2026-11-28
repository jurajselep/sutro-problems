#!/usr/bin/env bash
set -euo pipefail
label=$1
seconds=$2
seed=$3
mode=$4
shift 4
for sector in "$@"; do
    ./work/compound "work/$sector.ir" "$seed" "$seconds" "work/$label-$sector" "$mode" "$sector" > "work/$label-$sector.log"
done
