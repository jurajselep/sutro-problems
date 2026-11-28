#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root=$(compgen -G '../../attempts/attempt_0146*/work/clean_source_replay')
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export LEAN_PATH="$PWD/work/olean:$root/.lake/build/lib/lean"
exec lean "$@"
