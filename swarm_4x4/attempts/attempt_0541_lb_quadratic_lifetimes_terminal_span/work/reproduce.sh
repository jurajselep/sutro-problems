#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=../../..
python3 work/make_control.py
python3 work/emit_fixture.py
python3 work/hybrid_profile.py work/{aligned,staggered}_2loss.ir > work/paired.jsonl
python3 work/hybrid_profile.py candidate/best_4x4.ir ../attempt_0112*/work/best_r25.ir \
  ../attempt_0527*/work/reordered_positive.ir \
  ../attempt_0451*/work/{strassen0_8402,image_carry_high}.ir \
  ../attempt_0501*/work/rotation_{retention,recomputation}_{high,cheap}.ir > work/hybrid.jsonl
python3 work/hybrid_profile.py ../attempt_0351*/work/*.ir ../attempt_0365*/work/*.ir \
  ../attempt_0487*/work/*.ir ../attempt_0303*/work/*.ir ../attempt_0499*/work/*.ir \
  ../attempt_0515*/work/*.ir ../attempt_0465*/work/*.ir ../attempt_0225*/work/*.ir > work/hybrid_stress.jsonl
python3 - <<'PY'
import hashlib
import json
from pathlib import Path

with open("work/paired.jsonl") as rows:
    aligned, staggered = map(json.loads, rows)
assert aligned["score"] == staggered["score"] == 1048
assert aligned["critical"][2]["width"] == 35
assert staggered["critical"][1]["width"] == 35
assert staggered["critical"][2]["width"] == 36
assert aligned["critical"][2]["tier"] == staggered["critical"][2]["tier"] == 12
with open("work/hybrid.jsonl") as rows:
    base, low, *_ = map(json.loads, rows)
assert (base["score"], low["score"]) == (665, 1038)
assert all(row["critical"][2]["quadratic"] == 3 for row in (base, low))
rowfile = next(Path("..").glob("attempt_0250_*/work/minimum-rows.log"))
raw = rowfile.read_text().splitlines()[4:]
digest = hashlib.sha256(("\n".join(raw) + "\n").encode()).hexdigest()
assert digest == "5124e4364f7b3462adba5981a8e9df85ad3b97c91b2c96040be01bf2a1c7dcd0"
rows = [tuple(map(int, row.split())) for row in raw]
assert len(rows) == 21 and all(row[12] == 10 for row in rows)
assert not any(row[12] >= 11 for row in rows)
print("Paired and baseline quotient assertions passed. Conditional frontier: 21 -> 0.")
PY
bash work/check.sh gate
