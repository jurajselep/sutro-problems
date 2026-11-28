#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
../../.venv/bin/python work/corridor.py
../../.venv/bin/python work/rotation.py
python3 work/make_fixture.py
bash work/check.sh gate
cache=$(realpath ../attempt_0196*/work/replay)/.lake/build/lib/lean
LEAN_PATH="$PWD/work/olean:$cache" lean +leanprover/lean4:v4.36.0 work/Fixture.lean
