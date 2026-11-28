"""Independently check stored operand-stage schedules against their row budgets."""
import json
from pathlib import Path

from anchored_second import verify

for path in sorted(Path(__file__).resolve().parent.glob('anchor-*.json')):
    w = json.loads(path.read_text())
    verify(w['row'], w['distinct'], w['clean'], w['ops'], w['products'])
    print(path.stem, 'ADD/COPY replay passed',
          'abstract cancellations', sum(op[0] == 'cancel' for op in w['ops']))
