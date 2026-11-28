"""Certify the timed fixed hinge and rotation traces against cap 665."""
from ast import literal_eval
import re
import sys

from hinge468 import generate
from panel468 import ROOT, W, base, ea, ops
from rotate468 import trials

sys.path.insert(0,str(next(ROOT.glob('attempts/attempt_0316*/work'))))
from pricing import price

for name, probes in (('hinge', generate()), ('rotate', trials())):
    cases = dict(probes)
    for line in (W/f'{name}.log').read_text().splitlines():
        match = re.match(r"^(.+) (\d+) False \[",line)
        if not match:
            continue
        label = literal_eval(match[1])
        order = cases[label]
        pg = ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order],base.outputs))
        _, _, _, reads, cliques, peak = ea.extract_liveness_and_cliques(pg)
        caps = [2*t-1 for t in range(1,(peak+2)//2+1)]
        floor, _, _ = price(reads, {sum(1<<v for v in c):caps for c in cliques})
        print(name,label,'FEASIBLE',match[2],'INTEGER LOWER BOUND',(floor+1023)//1024,flush=True)
