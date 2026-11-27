#!/bin/bash
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
work=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$work/../../../.." && pwd)
cd "$root"
for step in 0 4 2; do
  for seed in 48 40; do
    if [ "$seed" = 48 ]; then
      ir=swarm_4x4/attempts/attempt_0048_ub_outer_tempering_outer_667_tempering/candidate/best_4x4.ir
    else
      ir=swarm_4x4/attempts/attempt_0040_ub_outer_schedule_early_output/work/best_early_outer.ir
    fi
    label="$seed-stride-$step"
    printf '%s %s\n' "$label" "$(date -u +%T)"
    /usr/bin/time -f 'wall %e s; peak %M KiB' swarm_4x4/.venv/bin/python "$work/certify.py" "$work/$label.npz" . "$ir" "$work/$label.ir" --mode all --stride "$step" --goal 665 --seconds 4 > "$work/$label.log" 2>&1
    cat "$work/$label.log"
    swarm_4x4/.venv/bin/python "$work/certify.py" --replay "$work/$label.npz" . "$ir" "$work/$label.ir" --mode all --stride "$step" --goal 665
  done
done
