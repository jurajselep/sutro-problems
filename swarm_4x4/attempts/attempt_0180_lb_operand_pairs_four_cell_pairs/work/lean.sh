#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
export LEAN_PATH="$PWD/work/obj:$(realpath ../attempt_0171*/work/check)"
lean +leanprover/lean4:v4.36.0 --root="$PWD/candidate/lean" "$@"
