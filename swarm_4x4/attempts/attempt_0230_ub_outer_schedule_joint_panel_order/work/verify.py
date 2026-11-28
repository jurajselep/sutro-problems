"""Replay a paired-region witness with all relevant address tiers."""
import argparse
from collections import Counter
import json
from math import isqrt
from pathlib import Path

from pairs import W, allocate, base, ea, ops, sem
from matmul import matmul

ap = argparse.ArgumentParser()
ap.add_argument('row',type=Path)
ap.add_argument('output',type=Path)
args=ap.parse_args()
row=json.loads(args.row.read_text())
score,ir=allocate(row['order'],wide=True)
assert ir is not None and score<=row['score']
args.output.write_text(ir)
trace=ea.canonicalize_ssa(ea.SSAProgram([ops[g] for g in row['order']],base.outputs))
peak=ea.extract_liveness_and_cliques(trace)[-1]
print('peak live values',peak,'last relevant tier',(peak+2)//2)
pos={g:i for i,g in enumerate(row['order'])}
for p,q in row['target']:
    print('partial',sem[ops[p].dest],'old span',q-p,'new span',pos[q]-pos[p])
for name, text in [('control',(W/'control.ir').read_text()),('witness',ir)]:
    _, instructions, outputs = matmul._parse(text)
    cost = Counter()
    for op, operands in instructions:
        sources = operands if len(operands)==2 and op!='copy' else operands[1:]
        cost[op] += sum(isqrt(a-1)+1 for a in sources)
    cost['exit'] = sum(isqrt(a-1)+1 for a in outputs)
    print(name, matmul.score_4x4(text), dict(cost))
