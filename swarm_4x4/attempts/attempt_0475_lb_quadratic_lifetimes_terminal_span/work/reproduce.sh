#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONPATH="$(realpath ../../..)"
export PYTHONDONTWRITEBYTECODE=1

low=(../attempt_0112_*/work/best_r25.ir)
signature=(../attempt_0415_*/work/*.ir)
strassen=(../attempt_0451_*/work/strassen0_8402_colored.ir)
controls=(candidate/best_4x4.ir "${low[@]}" "${signature[@]}" "${strassen[@]}")
python3 work/frontier_windows.py "${controls[@]}"
python3 work/frontier_windows.py --recombine --tier 25 "${controls[@]}"
python3 work/make_witness.py
python3 - <<'PY'
from pathlib import Path

summary = next(Path('..').glob('attempt_0250_*/work/minimum-rows.log'))
rows = [tuple(map(int, row.split())) for row in summary.read_text().splitlines()[4:]]
assert len(rows) == 21 and all(row[11:13] == (20, 10) for row in rows)
print('Recorded cap-448 rows with R16=20 and R25=10:', len(rows))
PY
bash work/check.sh gate
export LEAN_PATH="$PWD/work/olean:$PWD/work"
lean=(lean +leanprover/lean4:v4.36.0)
"${lean[@]}" --root=work -o work/WitnessData.olean work/WitnessData.lean
"${lean[@]}" work/Witness.lean
