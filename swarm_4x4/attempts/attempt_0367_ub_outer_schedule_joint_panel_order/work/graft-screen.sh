#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
names=(control 0316 0329 0342 0352)
for prefix in "${names[@]}"; do
  for suffix in "${names[@]}"; do
    if [[ "$prefix" = "$suffix" ]]; then
      continue
    fi
    a=work/control.ir
    b=work/control.ir
    if [[ "$prefix" != control ]]; then
      a=$(realpath ../attempt_"${prefix}"_*/candidate/best_4x4.ir)
    fi
    if [[ "$suffix" != control ]]; then
      b=$(realpath ../attempt_"${suffix}"_*/candidate/best_4x4.ir)
    fi
    stem="work/cross-$prefix-$suffix"
    ../../.venv/bin/python work/cutoff.py --anchor "$a" --tail "$b" --min-cut 35 \
      --out "$stem.ir" > "$stem.log"
  done
done
