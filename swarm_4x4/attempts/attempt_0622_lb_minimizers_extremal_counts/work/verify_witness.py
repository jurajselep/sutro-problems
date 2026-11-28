"""Check the band lift with Python integers, independently of CP-SAT."""
from collections import Counter
import csv
import json
from math import isqrt
from pathlib import Path

here = Path(__file__).resolve().parent
w = json.loads((here / "witness.json").read_text())
row = w["row"]
archive = next(here.parents[2].glob("attempts/attempt_0597_*/work/address_lifts.tsv"))
with archive.open() as stream:
    assert any(row == {k: int(v) for k, v in r.items()}
               for r in csv.DictReader(stream, delimiter="\t"))
groups = {"pivot": "MM", "mul": "MM", "add": "NN", "copy": "N",
          "cancel": "QQ", "qadd": "QQ", "qcopy": "Q", "exit": "E"}
per_address = Counter()
op_counts = Counter()
cancellation = 0
for op, *src in w["instructions"]:
    assert len(src) == len(groups[op])
    if op in ("pivot", "mul", "add", "qadd"):
        assert src[0] != src[1]
    per_address.update(zip(src, groups[op]))
    op_counts[op] += 1
    if op == "cancel":
        cancellation += sum(a > 1 for a in src)
assert op_counts["pivot"] == 1
assert op_counts["pivot"] + op_counts["mul"] == row["P"]
assert op_counts["qadd"] == 32 and op_counts["add"] == row["D"] - 32
assert cancellation == row["d"]
pivots, dests, originals, missed = [], [], [], []
assert [a["address"] for a in w["addresses"]] == list(range(1, 36))
for a in w["addresses"]:
    addr = a["address"]
    n, m, q, e = counts = [per_address[addr,k] for k in "NMQE"]
    assert counts == a["reads"]
    assert 0 <= e <= 1 and sum(counts) > 0
    role = a["original"]
    assert role in (0,1,2)
    if role:
        originals.append(addr)
        assert n >= 1 if role == 1 else m >= 4
    if role == 2:
        missed.append(addr)
    if a["pivot_source"]:
        pivots.append(addr)
        assert m >= 1
    if a["pivot_dest"]:
        dests.append(addr)
        assert q >= 1 and addr <= 25
assert len(originals) == 32 and len(missed) == row["c"]
assert len(dests) == 1 and len(pivots) == 2 and dests[0] in pivots
assert w["instructions"][0][0:2] == ["pivot", dests[0]]
assert set(w["instructions"][0][1:]) == set(pivots)
intervals = list(zip((0,1,4,9,16,25), (1,4,9,16,25,36)))
by_band = [[sum(v for (a,k),v in per_address.items() if lo < a <= hi and k == kind)
            for kind in "NMQE"] for lo,hi in intervals]
assert by_band == w["bands"]
for s in (0,1,4,9,16,25):
    observed = [sum(v for (a,k),v in per_address.items() if a > s and k == kind)
                for kind in "NMQE"]
    for prefix,value in zip("nmqe", observed):
        if prefix + str(s) in row:
            assert value == row[prefix+str(s)]
    if s == 0:
        assert sum(observed[:3]) == row["t0"] and observed[3] == 16
    if s == 1:
        assert observed[3] == 15
    if s >= 9:
        assert sum(observed) == row["r"+str(s)]
cost = sum((isqrt(a-1)+1)*v for (a,_),v in per_address.items())
assert cost == 449
assert row["m0"] == 2 * row["P"]
print("Verified cost", cost, "pivot", w["instructions"][0][1:], "categories", dict(op_counts))
