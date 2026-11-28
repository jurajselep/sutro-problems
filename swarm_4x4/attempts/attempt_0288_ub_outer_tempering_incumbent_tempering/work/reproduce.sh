#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
case "${1:-check}" in
    check) bash work/check.sh "${2:-candidate/best_4x4.ir}" ;;
    first)
        ../../.venv/bin/python work/adjoint.py 5
        ../../.venv/bin/python ../../.locked_eval/evaluator.py --mode ub --ir work/first.ir
        ;;
    routes)
        ../../.venv/bin/python work/force_route.py 100 work/incumbent.ir work/frontier_checkpoint.ir work/hot_seed.ir work/splice_best.ir
        ;;
    *) exit 2 ;;
esac
