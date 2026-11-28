#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python3 work/quotient_only_cases.py > work/quotient_only_cases.txt
g++ -std=c++20 -O3 -Wall -Wextra work/restriction_witness.cpp -o work/restriction_witness
timeout 55s work/restriction_witness < work/quotient_only_cases.txt > work/quotient_only_witness.log
cut -d ' ' -f 1-3 work/quotient_only_witness.log > work/quotient_only.log
python3 work/wedge_representatives.py > work/wedge_representatives.log
python3 work/quotient_witness.py --rows > work/quotient_witness_rows.txt
g++ -std=c++20 -O3 -Wall -Wextra work/character_scan.cpp -o work/character_scan
work/character_scan < work/quotient_witness_rows.txt > work/character_scan.log
python3 - <<'PY'
import json
manifest = json.load(open("work/quotient_witness_manifest.json"))
measured = 0
for line in open("work/character_scan.log"):
    i, rank, character = map(int, line.split())
    assert rank % 2 == 0
    assert rank // 2 <= manifest[i]["quotient"], (manifest[i], rank, character)
    measured += 1
assert measured == len(manifest)
print(f"All 65,535 nonzero characters for each of {measured} restrictions fail to improve the quotient.")
PY
