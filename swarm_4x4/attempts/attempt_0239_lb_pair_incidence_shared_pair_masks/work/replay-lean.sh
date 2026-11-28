#!/bin/bash
set -eu
export LEAN_PATH="$PWD/work/olean"
lean +leanprover/lean4:v4.36.0 "$@"
