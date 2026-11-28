#!/bin/bash
set -euo pipefail
work=$(cd "$(dirname "$0")" && pwd)
area=$(cd "$work/../../.." && pwd)
cpu=$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')
pin=(taskset -c "$cpu")
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
compiler=(g++ -O3 -std=c++20 -pthread -I "$(echo "$area"/attempts/attempt_0055*/work)")
"${compiler[@]}" "$work/relabel.cpp" -o "$work/relabel"
"${compiler[@]}" "$work/retime.cpp" -o "$work/retime"
"${compiler[@]}" "$work/capture.cpp" -o "$work/capture"
base=$(echo "$area"/snapshots/snap_0146*/best_4x4.ir)
for source in base forest replica; do
 case "$source" in
 base) ir=$base; seed=195017;;
 forest) ir=$(echo "$area"/attempts/attempt_0184*/candidate/best_4x4.ir); seed=195184;;
 replica) ir=$(echo "$area"/attempts/attempt_0185*/candidate/best_4x4.ir); seed=195185;;
 esac
 "${pin[@]}" "$work/relabel" "$ir" "$work/${source}_" 120 "$seed" 50000 > "$work/$source.log"
done
"${pin[@]}" "$area/.venv/bin/python" "$work/price.py"
"${pin[@]}" "$work/retime" "$work/best_changed.ir" "$work/retimed_" > "$work/retime.log"
"${pin[@]}" "$area/.venv/bin/python" "$work/price_retime.py"
"${pin[@]}" "$work/capture" "$work/final_changed.ir" "$work/captured_" > "$work/capture.log"
"${pin[@]}" "$area/.venv/bin/python" "$work/price_retime.py" captured final_changed.ir final_capture.ir capture.json
