from collections import defaultdict, Counter
from pathlib import Path
import itertools
import json
import random
import sys

W = Path(__file__).resolve().parent
S = W.parents[2]
sys.path[:0] = [str(S.parent), str(next((S/'attempts').glob('attempt_0075*'))/'work')]
import exact_alloc as ea

base, addresses = ea.parse_ir_to_ssa((W/'control.ir').read_text())
ops = base.ops
n = len(ops)
identity = tuple(range(n))
producer = {op.dest: i for i, op in enumerate(ops)}
uses = defaultdict(list)
for i, op in enumerate(ops):
    for v in op.srcs:
        uses[v].append(i)
pred = [set(producer[v] for v in op.srcs if v in producer) for op in ops]
succ = [set(uses[op.dest]) for op in ops]
tags = ea.decompile_semantics(base)
targets = [(i, next(iter(succ[i]))) for i, op in enumerate(ops)
           if op.code == 'add' and succ[i]]
ea.TIER_CAPS_8 = tuple(2*t-1 for t in range(1, n+33))

def allocate(order, wide=False, limit=1):
    trace = ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order], base.outputs))
    peak = ea.extract_liveness_and_cliques(trace)[-1]
    tiers = (peak+2)//2 if wide else 7
    allocation, score, exact = ea.solve_tier_exact(trace, max_tier=tiers, time_limit=limit)
    if exact and allocation:
        ir = ea.emit_ir_from_ssa(trace, allocation)
        assert ea.verify_and_score_ir(ir) == score
        return score, ir
    return None, None

def boundary(region):
    return {v for i in region for v in ops[i].srcs if producer.get(v) not in region}

if __name__ == '__main__':
    for a,b in sorted(targets, key=lambda x:x[0]-x[1]):
        print(a,b,b-a,tags[ops[a].dest],sorted(pred[a]),sorted(pred[b]))
    print('control',allocate(identity,True)[0])
