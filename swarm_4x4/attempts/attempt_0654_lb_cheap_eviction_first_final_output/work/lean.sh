#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
locallib="$PWD/work/olean"
accepted=$(realpath ../attempt_0617_*/work/olean)
base=$(realpath ../attempt_0602_*/work/test/.lake/build/lib/lean)
old=$(realpath ../attempt_0298_*/work/olean)
export LEAN_PATH="$locallib:$accepted:$base:$old"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
