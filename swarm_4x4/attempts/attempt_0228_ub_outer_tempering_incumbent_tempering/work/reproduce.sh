#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python_bin=../../.venv/bin/python
if [[ ${1:-} == --orient-round ]]; then
    "$python_bin" work/joint_routes.py work/orient_checkpoint.ir work/replay_orient_joint.ir \
        --seconds 45 --global-model --shift --guide --round-trials 46
    "$python_bin" ../../.locked_eval/evaluator.py --mode ub --ir work/replay_orient_joint.ir
    exit
fi
if [[ ${1:-} == --orient ]]; then
    restart=(../attempt_0055*/work/restart)
    "${restart[0]}" work/orient_best.ir 22806 62 work/replay_orient 3
    "$python_bin" ../../.locked_eval/evaluator.py --mode ub --ir work/replay_orient.ir
    exit
fi
if [[ ${1:-} == --round ]]; then
    "$python_bin" work/joint_routes.py work/tempered_checkpoint.ir work/replay_joint.ir \
        --seconds 66 --global-model --shift --guide --round-trials 789
    "$python_bin" ../../.locked_eval/evaluator.py --mode ub --ir work/replay_joint.ir
    exit
fi
if [[ ${1:-} == --search ]]; then
    "$python_bin" work/adjoint_a.py
    engine=(../attempt_0117*/work/native_engine)
    "${engine[0]}" work/probe_best.ir 228 140 work/replay_reverse 1
    restart=(../attempt_0055*/work/restart)
    "${restart[0]}" work/replay_reverse.ir 22803 145 work/replay_tempered 3
    "$python_bin" work/joint_routes.py work/replay_tempered.ir work/replay_joint.ir \
        --seconds 42 --global-model --shift --guide
    exit
fi
ir=${1:-candidate/best_4x4.ir}
"$python_bin" ../../.locked_eval/evaluator.py --mode ub --ir "$ir"
"$python_bin" work/audit.py "$ir"
checker=(../attempt_0075*/work/check_witness.sh)
bash "${checker[0]}" "$ir"
