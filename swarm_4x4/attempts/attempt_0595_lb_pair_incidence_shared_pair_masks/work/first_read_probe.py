"""Check the high-address occurrence ledger for the surviving pivot cases.

The witness is a projection onto physical read order, with no arithmetic or
low-cell lifetime constraints. It does not encode a valid matmul program.
"""
from collections import Counter
import json

inputs = set(range(1, 33))
footprint = set(range(1, 36))

witnesses = [
    dict(destination=1, operands=[1, 2], before_pivot=[17],
         between_cuts=list(range(18, 31)), after_late_cut=[17, 31, 32, 33, 34, 35]),
    dict(destination=1, operands=[1, 17], before_pivot=[],
         between_cuts=list(range(18, 31)), after_late_cut=[17, 31, 32, 33, 34, 35]),
]
for w in witnesses:
    pivot = [a for a in w["operands"] if a > 16]
    early = w["before_pivot"] + pivot + w["between_cuts"]
    later = w["after_late_cut"]
    full = Counter(early + later)
    assert set(range(1, 17)) | full.keys() == footprint
    assert len(early) == len(set(early)) == 14 and set(early) <= inputs
    assert len(later) == len(set(later)) == 6
    assert inputs - set(range(1, 17)) - set(early) == {31, 32}
    assert sum(full.values()) == 20
    assert sum(n for a, n in full.items() if a > 25) == 10
    assert len(w["before_pivot"]) + len(pivot) <= 1
    assert w["destination"] in w["operands"] and 1 <= w["destination"] <= 16
    assert all(a in later and a <= 25 for a in pivot)
print(json.dumps(witnesses, indent=2))
