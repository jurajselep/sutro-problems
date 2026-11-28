#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for module in "$@"; do
  path="Matmul4x4/$module"
  rm -f "work/olean/$path.olean"
  # The cache supplies imports. Avoid overwriting a shared symlink.
  bash work/lean.sh --deps "candidate/lean/$path.lean" >/dev/null
  rm -f "work/olean/$path.olean"
  bash work/lean.sh -o "work/olean/$path.olean" "candidate/lean/$path.lean"
done
