#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
control=candidate/best_4x4.ir
previous=(../../attempts/attempt_0265*/work/switch*.ir)
run() {
    local name=$1
    shift
    "$py" work/bridge.py "work/replay_$name" "$@" --projected >"work/replay_$name.log"
}
run plateau "$control" "${previous[@]}" --seconds 105 --mode single --cap 900 --parents 3
"$py" work/choose_seeds.py work/replay_plateau.jsonl.gz > work/replay_seeds.log
alternates=(work/alt328_*.ir)
run split "$control" "${previous[@]}" --seconds 45 --single-cap 0 --mode split --radius 22 --cap 350 --parents 28
run handoff "$control" "${previous[@]}" --seconds 50 --single-cap 0 --cap 1200 --parents 3
run replacement "$control" "${previous[@]}" --seconds 100 --single-cap 0 --mode replace --radius 18 --cap 2300 --parents 3
run coupled "$control" "${alternates[@]}" --seconds 109 --single-cap 0 --mode coupled --radius 6 --cap 1400 --parents 40
run packets "$control" "${alternates[@]}" --seconds 109 --single-cap 0 --mode packets --radius 7 --cap 1100 --parents 32
run trees "$control" "${alternates[@]}" --seconds 93 --single-cap 0 --mode trees --radius 18 --cap 950 --parents 35
run fanout "$control" "${alternates[@]}" --seconds 62 --single-cap 0 --mode fanout --radius 10 --screen 663 --cap 640 --parents 50
run direct "$control" --seconds 108 --single-cap 15000 --parents 0 --all-relocations
"$py" work/audit_graph.py work/replay_{plateau,split,handoff,replacement,coupled,packets,trees,fanout,direct}
