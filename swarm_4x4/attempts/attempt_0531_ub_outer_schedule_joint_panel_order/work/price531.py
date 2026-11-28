"""Replay timed fixed traces and certify integer capacity-price lower bounds."""
import re
import sys
from panel531 import W, ROOT, base, ea, ops, pilot, releases
from stairs531 import trials
from tailturn531 import trials as turns

sys.path.insert(0, str(next(ROOT.glob("attempts/attempt_0316*/work"))))
from pricing import price

for name, orders in (("pilot",pilot()), ("stairs",trials()), ("tailturn",turns())):
    log = (W / f"{name}.log").read_text().splitlines()
    records = [line for line in log if line.startswith("(")]
    tested = set()
    bounds = []
    index = 0
    for label, order in orders:
        if order in tested or not releases(order):
            continue
        tested.add(order)
        line = records[index]
        index += 1
        assert line.startswith(repr(label)+" ")
        if not re.match(r"\d+ False ", line[len(repr(label))+1:]):
            continue
        p = ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order], base.outputs))
        _, _, _, reads, cliques, peak = ea.extract_liveness_and_cliques(p)
        caps = [2*t-1 for t in range(1,(peak+2)//2+1)]
        rows = {sum(1 << v for v in clique):caps for clique in cliques}
        floor, _, _ = price(reads, rows)
        bound = (floor+1023)//1024
        bounds.append(bound)
        print(name, label, bound, flush=True)
    assert index == len(records)
    print("SUMMARY", name, "timed", len(bounds), "least bound", min(bounds, default=None), flush=True)
