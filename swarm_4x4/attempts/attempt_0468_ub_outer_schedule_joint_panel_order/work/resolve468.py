"""Replay timed fixed traces with an integer price certificate or longer solve."""
from ast import literal_eval
import re
import sys

from panel468 import ROOT, W, base, ea, ops, pull, recolor, releases

sys.path.insert(0, str(next(ROOT.glob("attempts/attempt_0316*/work"))))
from pricing import price

for path in (W/'ribbons0.log',W/'ribbons1.log'):
    for line in path.read_text().splitlines():
        match = re.match(r"^(.+) (\d+) False \[",line)
        if not match:
            continue
        label, previous = literal_eval(match[1]), int(match[2])
        _, cut, packet, folded = label
        order = pull(cut, packet, folded)
        pg = ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order], base.outputs))
        _, _, _, reads, cliques, peak = ea.extract_liveness_and_cliques(pg)
        caps = [2*t-1 for t in range(1,(peak+2)//2+1)]
        floor, _, _ = price(reads,{sum(1<<v for v in c):caps for c in cliques})
        if floor > 665*1024:
            print(label,'FEASIBLE',previous,'INTEGER LOWER BOUND',(floor+1023)//1024,flush=True)
            continue
        cost, optimal, ir = recolor(order, 8)
        print(label, 'ALLOCATION',cost,optimal, releases(order),flush=True)
        if ir and cost <= 665:
            (W/'resolved.ir').write_text(ir)
            (W/'resolved.order').write_text(' '.join(map(str,order))+'\n')
