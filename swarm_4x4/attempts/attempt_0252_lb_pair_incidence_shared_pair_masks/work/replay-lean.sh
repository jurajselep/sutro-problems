#!/bin/bash
set -eu
export LEAN_PATH="$PWD/work/olean:$PWD/../attempt_0196_lb_minimizers_parallel_character_replay/work/replay/.lake/build/lib/lean"
lean +leanprover/lean4:v4.36.0 "$@"
