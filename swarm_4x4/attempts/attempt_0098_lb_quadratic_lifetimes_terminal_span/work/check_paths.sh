#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
export LEAN_PATH="$PWD/work/check:$PWD/../attempt_0085_lb_quadratic_lifetimes_terminal_span/work/lean-cache"
lean +leanprover/lean4:v4.36.0 "$@"
