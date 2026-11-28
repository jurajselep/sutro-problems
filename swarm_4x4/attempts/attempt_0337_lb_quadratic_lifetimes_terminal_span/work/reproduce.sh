#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
py=../../.venv/bin/python
low=(../attempt_0112_*/work/best_r25.ir)
controls=(../attempt_{0277,0291,0303,0311,0325}_*/work/*.ir)
mkdir -p work/witnesses
"$py" work/nested_residency.py --witness-dir work/witnesses candidate/best_4x4.ir "${low[0]}" | tee work/initial.log
"$py" work/nested_residency.py --slack 3 --witness-dir work/witnesses "${low[0]}" | tee work/pareto.log
"$py" work/nested_residency.py "${controls[@]}" | tee work/stress.log
"$py" work/weighted_certificate.py "${low[0]}" | tee work/certificate.log
"$py" work/optimal_faces.py candidate/best_4x4.ir "${low[0]}" | tee work/faces.log
"$py" work/make_fixture.py "${low[0]}" > work/Fixture.lean
bash work/check.sh | tee work/lean.log
