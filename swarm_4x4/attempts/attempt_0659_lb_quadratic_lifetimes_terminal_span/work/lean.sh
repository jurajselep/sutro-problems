#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=$(realpath ../attempt_0602_*/work/test/.lake/build/lib/lean)
old=$(realpath ../attempt_0298_*/work/olean)
control=$(realpath ../attempt_0617_*/work/olean)
export LEAN_PATH="$PWD/work/olean:$control:$cache:$old"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
