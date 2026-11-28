#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
bash ../attempt_0060_ub_paired_routes_joint_copy_slots/work/check_witness.sh "$1"
