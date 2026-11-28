#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0196_lb_minimizers_parallel_character_replay/work/replay/.lake/build/lib/lean)
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export LEAN_PATH="$PWD/work/olean:$base"
exec lean --root=candidate/lean "$@"
