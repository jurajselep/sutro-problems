#!/bin/bash
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
work=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$work/../../../.." && pwd)
cd "$root"
for seed in 48 40; do
  if [ "$seed" = 48 ]; then
    ir=swarm_4x4/attempts/attempt_0048_ub_outer_tempering_outer_667_tempering/candidate/best_4x4.ir
  else
    ir=swarm_4x4/attempts/attempt_0040_ub_outer_schedule_early_output/work/best_early_outer.ir
  fi
  /usr/bin/time -f 'wall %e s; peak %M KiB' swarm_4x4/.venv/bin/python "$work/boundaries.py" . "$ir" "$work/post-$seed.npz" --seconds 30 --unbounded-top > "$work/post-$seed.log" 2>&1 && swarm_4x4/.venv/bin/python "$work/boundaries.py" . "$ir" "$work/post-$seed.npz" --replay --unbounded-top >> "$work/post-$seed.log" || true
  cat "$work/post-$seed.log"
done
