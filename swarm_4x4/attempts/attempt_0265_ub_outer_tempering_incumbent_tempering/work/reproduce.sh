#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
python=../../.venv/bin/python
alt_copy=(../attempt_0075*/work/s7502_1.ir)
alt_merge=(../attempt_0079*/work/early7904.ir)
seeds=(candidate/best_4x4.ir "${alt_copy[0]}" "${alt_merge[0]}")
g++ -std=c++20 -O3 -DNDEBUG work/replica_graph.cpp -o work/replica_graph
run() {
    local name=$1
    shift
    work/replica_graph "work/$name" "$@" >"work/$name.log"
}
SWITCH_ONLY=1 run probe 12 18000 0 5 12 36 "${seeds[0]}"
SWITCH_ONLY=1 run ranged 165 100000 1 4 12 75 "${seeds[@]}"
run graph 115 45000 1 5 18 62 "${seeds[@]}" &
run erase_fixed 65 85000 3 5 18 70 "${seeds[@]}" &
run erase_ranged 115 65000 4 5 18 75 "${seeds[@]}" &
run tree 105 32000 5 6 19 90 "${seeds[@]}" &
run tree_ranged 110 30000 6 5 15 90 "${seeds[@]}" &
run suffix 115 40000 7 5 16 85 "${seeds[@]}" &
run suffix_flex 110 50000 8 5 12 85 "${seeds[@]}" &
"$python" work/select_seeds.py ../attempt_0183*/work/{expanded,interleave}.irpack
run handoff 98 38000 9 6 18 115 "${seeds[0]}" work/seed_[01]_*.ir &
wait
"$python" work/audit.py --reprice --stride 41 work/{probe,ranged,graph,erase_fixed,erase_ranged,tree,tree_ranged,suffix,suffix_flex,handoff}
"$python" work/merge_graph.py work/combined.edges.gz work/{probe,ranged,graph,erase_fixed,erase_ranged,tree,tree_ranged,suffix,suffix_flex,handoff}
"$python" work/audit.py --verify "${seeds[0]}"
"$python" ../../scripts/ir_to_lean.py "${seeds[0]}" work/UpperBound.lean
echo '#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound' >>work/UpperBound.lean
LEAN_PATH="$(realpath ../../lean_proj/.lake/build/lib/lean)" lean +leanprover/lean4:v4.36.0 work/UpperBound.lean
run focus_parent 20 100000 9 5 18 1 work/switch_87.ir &
run focus_child 20 100000 9 5 18 1 work/switch_812.ir &
wait
"$python" work/audit.py --reprice --stride 5 work/focus_parent work/focus_child
PYTHONPATH="$(realpath ../../..)" "$python" ../attempt_0097*/work/price_boundary.py \
    --root "${seeds[0]}" work/single.exit.ir
