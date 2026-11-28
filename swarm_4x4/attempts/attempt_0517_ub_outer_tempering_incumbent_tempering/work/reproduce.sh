#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
py=../../.venv/bin/python
control=candidate/best_4x4.ir
flags=(-O3 -march=native -std=c++20 -pthread)

g++ "${flags[@]}" work/graph_probe.cpp -o work/graph
g++ "${flags[@]}" -DPROBE work/replay.cpp -o work/replay-probe
g++ "${flags[@]}" work/graph.cpp -o work/frontier
g++ "${flags[@]}" work/replay.cpp -o work/replay
g++ "${flags[@]}" work/direct.cpp -o work/direct

work/graph "$control" work/probe 517 10 >work/probe.log
work/replay-probe work/probe.irs work/probe.edges
work/direct "$control" work/direct.irs
"$py" -B work/exact.py work/direct.irs "$control" work/direct-exit.ir --seconds 160
"$py" -B work/exact.py work/probe.irs "$control" work/probe-exit.ir --limit 4000 --random --seconds 100
work/frontier "$control" work/frontier 51702 125 >work/frontier.log
work/frontier work/alternate.ir work/alternate 51703 55 >work/alternate.log
work/replay work/frontier.irs work/frontier.edges
work/replay work/alternate.irs work/alternate.edges

"$py" -B work/seam_batch.py work/probe.irs work/seam_batch --parents 12 --time 5
"$py" -B work/seam_batch.py work/probe.irs work/seam_limited --parents 16 --time 3 --tier-radius 1 --tier-budget 4
"$py" -B work/seam_batch.py work/probe.irs work/seam_fixed --parents 18 --time 2 --tier-radius 0 --a-relays --workers 2
"$py" -B work/seam_batch.py work/probe.irs work/seam_mobile --parents 5 --time 2 --tier-radius 1 --tier-budget 3 --mobile-relay --a-relays
"$py" -B work/audit_seam.py work/probe.irs work/seam_limited work/seam_fixed work/seam_mobile
"$py" -B work/union.py work/probe work/frontier work/alternate --seams work/seam_limited work/seam_fixed work/seam_mobile
cat work/frontier.near.irs work/alternate.near.irs work/seam_fixed.irs work/seam_limited.irs >work/near.irs
"$py" -B work/exact.py work/near.irs "$control" work/near-exit.ir --seconds 70
bash work/certify.sh "$control" work/Control.lean
bash work/certify.sh work/frontier.deep.ir work/DeepFrontier.lean
