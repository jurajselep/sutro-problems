#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
for tool in plateau transfer frontier; do
    g++ -std=c++20 -O3 "work/$tool.cpp" -o "work/$tool"
done
work/plateau work/incumbent.ir work/probe 391 8 2500 > work/probe.log
"$py" work/audit.py work/probe
"$py" work/edge_audit.py work/probe
"$py" work/refine.py direct work/direct --seconds 165
"$py" work/refine.py near work/probe.near --seconds 120
work/transfer work/incumbent.ir work/transfer 391 160 0 > work/transfer.log
work/transfer work/alternate.ir work/alternate 391 120 1 > work/alternate.log
for graph in transfer alternate; do
    "$py" work/audit.py "work/$graph"
    "$py" work/edge_audit.py "work/$graph"
done
work/frontier work/probe.irs work/frontier 120 391 > work/frontier.log
"$py" work/refine.py near work/transfer.near --seconds 115
"$py" work/refine.py near work/frontier.near --seconds 82
"$py" work/refine.py ties work/probe.irs --seconds 88
"$py" work/seam.py work/probe.irs work/seam --seconds 105
"$py" work/seam.py work/alternate.irs work/tail --tail --seconds 18
bash work/certify.sh work/incumbent.ir work/UpperBound.lean
bash work/certify.sh work/deep-tie.ir work/DeepTie.lean
