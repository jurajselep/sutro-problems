#!/bin/bash
set -eu
export LEAN_PATH="$PWD/work/olean:$PWD/../attempt_0073_lb_operand_pairs_four_cell_pairs/work/check"
lean +leanprover/lean4:v4.36.0 "$@"
