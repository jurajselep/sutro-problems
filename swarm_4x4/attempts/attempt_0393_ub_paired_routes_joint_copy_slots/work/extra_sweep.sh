#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
run() {
    local tag=$1
    shift
    ../../.venv/bin/python work/pinned_fork.py --roots 7 29 30 --forks 7 30 \
        --coincident-forks --pin-cut 75 --window 66 105 --width 4 \
        --prices work/prices.json --cap 673 --seconds 30 \
        --output "work/extra_${tag}.ir" "$@" > "work/extra_${tag}.log"
}
run relaxed --extra 2 --move-read 30 79 &
run both --extra 2 --move-read 30 79 --move-read 29 89 &
run written --extra 2 --two-written 7 30 &
run both_written --extra 2 --two-written 7 30 --move-read 30 79 --move-read 29 89 &
wait
