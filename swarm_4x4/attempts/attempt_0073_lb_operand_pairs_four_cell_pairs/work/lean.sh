#!/bin/bash
set -eu
export LEAN_PATH="$PWD/work/check"
lean +leanprover/lean4:v4.36.0 "$@"
