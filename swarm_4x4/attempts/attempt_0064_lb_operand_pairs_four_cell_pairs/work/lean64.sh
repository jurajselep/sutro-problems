#!/bin/bash
set -e
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0056_lb_operand_pairs_four_cell_pairs/work/olean)
export LEAN_PATH="$PWD/work/olean:$base"
lean +leanprover/lean4:v4.36.0 "$@"
