#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python=../../.venv/bin/python
prior=../attempt_0185_ub_paired_routes_joint_copy_slots/work
"$python" "$prior/dual_check.py" --output work/dual_replay.json
cmp work/dual_replay.json ../attempt_0268_ub_paired_routes_joint_copy_slots/work/dual.json
"$python" work/tight_paths.py | tee work/tight_paths_reproduced.log
mapfile -t roots < <(seq 0 31)
mapfile -t surviving < <(awk '$1=="root" && $8!="[]" {print $2}' work/tight_paths_reproduced.log)
for root in "${surviving[@]}"; do
    "$python" work/overlap_tables.py --dual work/dual_replay.json --roots "${roots[@]}" \
        --safe-slots --width 3 --relay-width 3 --recolor --relay-root "$root" \
        --objective count --separated --seconds 12 --output "work/tight_reproduced_$root.ir"
done
