#!/usr/bin/env bash
cd "$(dirname "$0")/.." || exit
a=(../attempt_0540*/work/clean/.lake/build/lib/lean)
b=(../attempt_0567*/work/compiled)
c=(../attempt_0565*/work/compiled)
export LEAN_PATH="$PWD/work/build"
exec lean +leanprover/lean4:v4.36.0 "$@"
