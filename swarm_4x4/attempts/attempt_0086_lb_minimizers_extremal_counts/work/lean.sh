#!/bin/bash
set -eu
frozen=( "$PWD"/../attempt_0073*/work/check )
export LEAN_PATH="$PWD/work/check:${frozen[0]}"
lean +leanprover/lean4:v4.36.0 "$@"
