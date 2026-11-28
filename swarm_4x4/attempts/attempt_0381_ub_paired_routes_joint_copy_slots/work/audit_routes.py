"""Describe physical input replica lifetimes and recompute read-cost totals."""
from collections import Counter
from math import isqrt
from pathlib import Path
import sys

from search_scipy import ea


def audit(path):
    program, addresses = ea.parse_ir_to_ssa(path.read_text())
    base = {r:r for r in range(32)}
    birth = {r:0 for r in range(32)}
    consumers = {}
    cost = Counter()
    for i, op in enumerate(program.ops, 1):
        birth[op.dest] = i
        if op.code == 'copy' and op.srcs[0] in base:
            base[op.dest] = base[op.srcs[0]]
        for s in op.srcs:
            cost[op.code] += isqrt(addresses[s]-1)+1
            consumers.setdefault(s, []).append((i,op.code))
    cost['exit'] = sum(isqrt(addresses[s]-1)+1 for s in program.outputs)
    print(path.name,dict(cost),'total',sum(cost.values()))
    for r in sorted(set(base.values())):
        locations = [(birth[v],consumers[v][-1][0],addresses[v],consumers[v])
                     for v,root in base.items() if root == r and v in consumers]
        for i,(start,end,a,uses) in enumerate(sorted(locations)):
            for other,finish,b,reads in sorted(locations)[i+1:]:
                if other < end and any(t>other and op=='mul' for t,op in uses) \
                        and any(t>other and op=='mul' for t,op in reads):
                    print('AB'[r//16],r%16//4,r%4,
                          (start,end,a,uses),(other,finish,b,reads))


for filename in sys.argv[1:]:
    audit(Path(filename))
