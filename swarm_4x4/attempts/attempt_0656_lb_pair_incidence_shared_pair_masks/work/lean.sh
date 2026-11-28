#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=$(realpath ../attempt_0645*/work/lean/.lake/build/lib/lean)
base=$(realpath ../attempt_0617*/work/olean)
export LEAN_PATH="$PWD/work/olean:$cache:$base"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
