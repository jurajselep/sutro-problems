#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONPATH=../../..
python3 -B work/make_pair.py
python3 -B work/test_module.py
python3 -B work/torsion_cut.py \
  candidate/best_4x4.ir ../attempt_0277_*/work/triple.ir \
  work/torsion.ir work/primitive.ir work/two_generators.ir \
  ../attempt_0415_*/work/*.ir ../attempt_0441_*/work/*.ir \
  ../attempt_0451_*/work/*.ir ../attempt_0112_*/work/best_r25.ir \
  ../attempt_0404_*/work/*.ir
../../.venv/bin/python -B work/color_pair.py
python3 -B work/torsion_cut.py work/{torsion,primitive,two_generators}_colored.ir
bash work/check.sh
