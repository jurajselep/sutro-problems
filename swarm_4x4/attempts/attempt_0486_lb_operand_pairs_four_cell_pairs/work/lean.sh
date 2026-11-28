#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=$(realpath ../attempt_0196_*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$cache"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
