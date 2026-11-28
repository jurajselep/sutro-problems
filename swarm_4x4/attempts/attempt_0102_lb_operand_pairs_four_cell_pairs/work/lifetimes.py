"""Trace operand presence between multiplication reads of the frozen classical IR."""
from collections import Counter, defaultdict
from pathlib import Path
import re

lines = Path(__file__).resolve().parents[1].joinpath('candidate/best_4x4.ir').read_text().splitlines()
memory = {a: 1 << i for i, a in enumerate(map(int, lines[0].split(',')))}
states = []
uses = defaultdict(list)
for line in lines[1:-1]:
    op, args = line.split()
    dst, *src = map(int, args.split(','))
    assert op in ('copy', 'mul', 'add', 'sub')
    states.append({memory[a] for a in range(1, 5) if memory.get(a)})
    x, *y = [memory[a] for a in src]
    if op == 'mul':
        assert x.bit_count() == y[0].bit_count() == 1
        for a, v in zip(src, (x, y[0])):
            uses[v].append((len(states)-1, a))
    memory[dst] = x if op == 'copy' else 0 if op == 'mul' else x ^ y[0]

intervals = []
for v, reads in uses.items():
    cheap = [t for t, a in reads if a <= 4]
    intervals.extend((s, t, v) for s, t in zip(cheap, cheap[1:]))
broken = [(s, t, v) for s, t, v in intervals if any(v not in st for st in states[s:t+1])]
peak = max((len({v for s, t, v in intervals if s <= cut <= t}), cut) for cut in range(len(states)))
count, cut = peak
active = sorted({v.bit_length()-1 for s, t, v in intervals if s <= cut <= t})
print('products', sum(map(len, uses.values()))//2)
print('cheap repeat intervals', len(intervals), 'broken',len(broken), 'distinct returned', len({v for s,t,v in broken}))
print('peak distinct obligations and instruction index',peak, 'input IDs',active)
for s,t,v in broken:
    print('broken', s,t,v.bit_length()-1, 'absent at',next(i for i in range(s,t+1) if v not in states[i]))
