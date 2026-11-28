#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0051_lb_copy_charge_clean_directions/work/basis)
overlay=$(realpath ../attempt_0056_lb_operand_pairs_four_cell_pairs/work/olean)
cache=$(realpath ../../lean_proj/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$overlay:$base:$cache"
lean +leanprover/lean4:v4.36.0 "$@"
