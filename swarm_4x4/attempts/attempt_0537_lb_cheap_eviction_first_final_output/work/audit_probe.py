"""Replay the nested inequalities from every surviving CP-SAT witness."""
from collections import Counter
import json
from pathlib import Path

here = Path(__file__).resolve().parent
profiles = json.loads((here / "support_results.json").read_text())
counts = Counter()
for profile in profiles:
    data = profile["witness"]
    if data is None:
        continue
    e, pivot, lo, mid = profile["key"]
    assert data["exit_4"] == e and data[f"pivot_{pivot}"] == 1
    assert (data["final_0"], data["final_1"]) == (lo, mid)
    fields = ("final", "input", "untouched", "pre", "nonmul_pre", "mul_pre")
    p, initial, virgin, prefix, nonmul, mul = [
        [data[f"{field}_{i}"] for i in range(5)] for field in fields
    ]
    support = data["support"]
    assert sum(support) >= (0, 8, 12, 16)[sum(p)]
    for b in range(5):
        assert support[b] + virgin[b] <= initial[b]
        assert support[b] <= nonmul[b] + mul[b] <= prefix[b]
    for b in (1, 2, 3):
        assert sum(support) + sum(virgin[:b]) <= sum(initial[:b]) + sum(prefix[b:])
    assert sum(support) <= 17
    counts[e] += 1
assert counts == {0: 463, 1: 254}
print(f"Verified all {sum(counts.values())} witnesses.")
