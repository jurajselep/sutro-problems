#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1

python=../../.venv/bin/python
alt_copy=(../attempt_0075*/work/s7502_1.ir)
alt_merge=(../attempt_0079*/work/early7904.ir)

g++ -std=c++20 -O3 -DNDEBUG work/stage_graph.cpp -o work/stage_graph
POOL_CAP=2600 work/stage_graph 145 work/expanded 183 26000 \
    candidate/best_4x4.ir "${alt_copy[0]}" "${alt_merge[0]}" > work/expanded.log
INTERLEAVE=1 POOL_CAP=1100 work/stage_graph 75 work/interleave 183 12000 \
    "${alt_merge[0]}" > work/interleave.log
for prefix in expanded interleave; do
    "$python" work/check_archive.py "work/$prefix.irpack"
    "$python" work/graph_stats.py "work/$prefix"
done

g++ -std=c++20 -O3 -DNDEBUG work/locked_window.cpp -o work/locked_window
work/locked_window work/expanded.irpack work/window10 -1 10 70000 650 0 183 >work/window10.log
work/locked_window work/expanded.irpack work/window14 -1 14 160000 550 1 183 >work/window14.log
work/locked_window work/expanded.irpack work/window22 -1 22 160000 650 2 183 >work/window22.log
work/locked_window work/expanded.irpack work/window28 -1 28 140000 450 3 183 >work/window28.log
"$python" work/merge_windows.py work/expanded.irpack work/window_merged.irpack \
    work/window10.irpack work/window14.irpack work/window22.irpack work/window28.irpack
work/locked_window work/window_merged.irpack work/window_second -1 30 140000 600 0 183 >work/window_second.log
"$python" work/merge_windows.py work/expanded.irpack,work/window_merged.irpack \
    work/window_second_new.irpack work/window_second.irpack
