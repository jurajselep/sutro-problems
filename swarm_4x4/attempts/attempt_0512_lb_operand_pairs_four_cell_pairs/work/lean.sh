#!/bin/bash
set -eu
cache=(../attempt_0196_*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$(realpath "${cache[0]}"):$(realpath ../../lean_proj/.lake/build/lib/lean)"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
