#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python=../../.venv/bin/python
source=(../attempt_0451*/work/strassen0_8402.ir)
bash work/probe.sh candidate/best_4x4.ir "${source[@]}" ../attempt_0451*/work/strassen0_8402_colored.ir \
  --cuts 1 3 7 --tiers 4 25
for threshold in 4 9 16 25; do
    output="work/forced_high_$threshold.ir"
    "$python" work/target_color.py "${source[@]}" "$output" "$threshold"
    bash work/probe.sh "$output" --cuts 1 3 --tiers "$threshold"
    "$python" work/separator_probe.py "$output" 1 "$threshold"
    "$python" work/separator_probe.py "$output" 3 "$threshold"
done
"$python" work/make_separator_audit.py
bash work/check.sh
base=$(realpath ../attempt_0196*/work/replay)/.lake/build/lib/lean
LEAN_PATH="$PWD/work/olean:$base" lean +leanprover/lean4:v4.36.0 work/SeparatorAudit.lean
