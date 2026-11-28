#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
check=../attempt_0094_ub_paired_routes_joint_copy_slots/work/check.sh
bash "$check" work/control.ir work/check_control
bash "$check" candidate/best_4x4.ir work/check_candidate
