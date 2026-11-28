#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
cache=(../attempt_0196_*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$(realpath "${cache[0]}")"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
