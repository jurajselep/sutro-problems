#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=$(cd ../attempt_0196*/work/replay/.lake/build/lib/lean && pwd)
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export LEAN_PATH="$PWD/work/olean:$base"
exec lean --root=candidate/lean "$@"
