"""Replay the frozen typed count model with the new verified high-exit reserve."""
from collections import Counter
import json
from pathlib import Path
import runpy

WORK = Path(__file__).resolve().parent
PRIOR = next(WORK.parents[1].glob("attempt_0286*/work/probe.py"))
# The baseline loader verifies the raw-row SHA against the frozen frontier.
baseline = runpy.run_path(str(PRIOR))
rows, check = baseline["rows"], baseline["check"]
assert len(rows) == 21


def audit(row, bands):
    """Independently check both exact occupancies and the read charges."""
    _, _, _, n4, m4, q4, t0, _, _, e4, r9, r16, r25, _ = row
    tails = (t0 + 16, n4 + m4 + q4 + e4, r9, r16, r25, 0)
    caps = (4, 5, 7, 9, r25)
    assert sum(b["exit"] for b in bands) == 16
    assert sum(b["exit"] for b in bands[1:]) == e4
    assert sum(b["pivot"] for b in bands) == 1
    permanent = []
    operands = []
    for b, (band, cap) in enumerate(zip(bands, caps, strict=True)):
        p = band["final"]
        a = cap - p
        permanent.append(p)
        operands.append(a)
        assert band["pivot"] <= a and p <= band["exit"] <= cap
        reads = tails[b] - tails[b + 1]
        assert band["pre"] + a + band["exit"] + band["pivot"] <= reads
    assert permanent[0] + operands[0] == 4
    assert permanent[1] + operands[1] == 5
    assert sum(permanent[:2]) + sum(operands[:2]) == 9

results = []
for row in rows:
    baseline_two = check(row, True, high_exit_min=2)
    retained = check(row, True)
    assert baseline_two is not None and baseline_two[-1]["exit"] == 2
    assert retained is not None and retained[-1]["exit"] <= 1
    one_high = check(row, True, high_exit_min=1)
    assert one_high is not None and one_high[-1]["exit"] == 1
    audit(row, baseline_two)
    audit(row, retained)
    audit(row, one_high)
    results.append({
        "row": row,
        "excluded_two_high": baseline_two,
        "retained": retained,
        "one_high": one_high,
    })

print(f"Two-high-exit branch: {len(results)}/{len(rows)} before, 0/{len(rows)} after.")
print(f"Unrestricted minimum rows: {len(results)}/{len(rows)} survive at cost 448.")
print("Rows with an exact one-high-exit witness:", len(results))
print("Unrestricted witnesses by high exit count:",
      dict(sorted(Counter(r["retained"][-1]["exit"] for r in results).items())))
occupancies = Counter()
for r in results:
    p = r["retained"][0]["final"]
    q = r["retained"][1]["final"]
    occupancies[p, 4-p, q, 5-q] += 1
print("Unrestricted witnesses by (P1–4, A1–4, P5–9, A5–9):",
      dict(sorted(occupancies.items())))
(WORK / "nested_witnesses.json").write_text(json.dumps(results, indent=2) + "\n")
