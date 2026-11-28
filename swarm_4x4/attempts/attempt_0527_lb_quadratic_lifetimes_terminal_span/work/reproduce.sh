#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python=../../.venv/bin/python
low=(../../attempts/attempt_0112_*/work/best_r25.ir)
positive=(../attempt_0451*/work/image_carry_high.ir)

"$python" work/unopened_completion.py "${low[@]}" candidate/best_4x4.ir "${positive[@]}"
"$python" work/unopened_completion.py ../attempt_0451*/work/strassen0_8402.ir     ../attempt_0501*/work/rotation_{retention,recomputation}_{high,cheap}.ir     ../attempt_0487*/work/two_evictions.ir ../attempt_0515*/work/forced_high_25.ir
"$python" work/placement_control.py "${low[@]}" work/reordered_low_r25.ir
"$python" work/placement_control.py "${positive[@]}" work/reordered_positive.ir
"$python" work/all_characters.py "${low[@]}" candidate/best_4x4.ir work/reordered_positive.ir
"$python" work/completion_small.py
c++ -std=c++20 -O3 work/placement_census.cpp -o work/placement_census
work/placement_census
"$python" work/make_fixture.py
bash work/check.sh gate
base=$(realpath ../attempt_0196*/work/replay)/.lake/build/lib/lean
LEAN_PATH="$PWD/work/olean:$base" lean +leanprover/lean4:v4.36.0 work/Fixture.lean
