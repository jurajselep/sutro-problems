"""Replay a separator witness with unrestricted exact allocation and independent checks."""
import argparse
from collections import Counter
import importlib.util
import json
from math import isqrt
from pathlib import Path

from separator import S, W, allocate, ops, producer, sem
from matmul import matmul

p = argparse.ArgumentParser()
p.add_argument('witness', type=Path)
p.add_argument('--out', type=Path, default=W/'verified.ir')
args = p.parse_args()
record = json.loads(args.witness.read_text())
score, exact, ir = allocate(record['order'], wide=True, time_limit=25)
assert exact and ir and score <= record['score']
spec = importlib.util.spec_from_file_location('locked_eval', S/'.locked_eval/evaluator.py')
evaluator = importlib.util.module_from_spec(spec)
spec.loader.exec_module(evaluator)
evaluator.verify_golden_hashes()
for label, text in [('control', (W/'control.ir').read_text()), ('witness', ir)]:
    stats = evaluator.independent_verify_ir(text)
    _, instructions, outputs = matmul._parse(text)
    costs = Counter()
    for op, operands in instructions:
        sources = operands if len(operands)==2 and op!='copy' else operands[1:]
        costs[op] += sum(isqrt(a-1)+1 for a in sources)
    costs['exit'] = sum(isqrt(a-1)+1 for a in outputs)
    assert sum(costs.values()) == stats['ub_score']
    print(label, stats, dict(costs))
print({k:v for k,v in record.items() if k != 'order'})
print('target',sem[ops[record['partial']].dest])
print('boundary',[(v,sem[v],producer.get(v)) for v in record['boundary']])
print('region',[(i,ops[i].code,sem[ops[i].dest]) for i in record['region']])
args.out.write_text(ir)
