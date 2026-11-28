#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
base=$(cd "$here"/../attempt_0146*/work/clean_source_replay && pwd)
export LEAN_PATH="$here/work/olean:$base/.lake/build/lib/lean"
cd "$here/../../lean_proj"
exec lean --root="$here/candidate/lean" "$@"
