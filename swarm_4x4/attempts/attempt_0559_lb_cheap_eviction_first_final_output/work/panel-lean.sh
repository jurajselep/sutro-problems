#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export LEAN_PATH="$PWD/work/panel_olean"
exec lean --root=candidate/lean "$@"
