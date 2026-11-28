#!/usr/bin/env python3
"""Screen weighted cut-survival potentials over exact, versioned quadratic traces."""
from collections import Counter
from itertools import product
from pathlib import Path
from time import perf_counter
import sys

def trace(path):
    lines = path.read_text().splitlines()
    mem = {int(a): i for i, a in enumerate(lines[0].split(','))}
    addr = list(mem)
    lin, quad = [1 << i for i in range(32)], [0]*32
    steps = []
    for line in lines[1:-1]:
        op, nums = line.split()
        d, *sources = map(int, nums.split(','))
        src = [mem[a] for a in sources]
        if op == 'mul':
            a, b = (lin[i] for i in src)
            l, q = 0, 0
            for i in range(32):
                if (a >> i) & 1:
                    q ^= b << (32*i)
                if (b >> i) & 1:
                    q ^= a << (32*i)
        elif len(src) == 2:
            l, q = lin[src[0]] ^ lin[src[1]], quad[src[0]] ^ quad[src[1]]
        else:
            l, q = lin[src[0]], quad[src[0]]
        v = len(addr)
        mem[d] = v
        addr.append(d)
        lin.append(l)
        quad.append(q)
        steps.append((op, v, src))
    out = [mem[int(a)] for a in lines[-1].split(',')]
    return addr, lin, quad, steps, out

def rank(rows):
    basis = {}
    for row in rows:
        while row:
            bit = row.bit_length()
            if bit not in basis:
                basis[bit] = row
                break
            row ^= basis[bit]
    return len(basis)

def features(path, threshold):
    addr, _, q, steps, out = trace(path)
    high = lambda v: addr[v] > threshold
    live = set(out)
    def state():
        return (sum(map(high, live)), rank(q[v] for v in live if high(v)),
                rank(q[v] for v in live), rank(q[v] for v in live if not high(v)))
    after = state()
    # Features are the reverse changes of the four inventories, followed by
    # useful high products and useful high nonproducts newly born at this step.
    yield (*after, 0, 0), sum(map(high, out)), 'exit'
    for op,v,src in reversed(steps):
        birth = high(v) and v in live
        live.discard(v)
        live.update(src)
        before = state()
        yield (tuple(a-b for a,b in zip(before,after)) +
               (int(birth and op=='mul'),int(birth and op!='mul'))), sum(map(high, src)), op
        after = before

if __name__ == '__main__':
    start = perf_counter()
    fixtures = list(map(Path, sys.argv[1:])) or [Path('candidate/best_4x4.ir')]
    rows = {}
    full = 0
    for fixture in fixtures:
        for threshold in (1,4,9,16,25):
            for vector, budget, op in features(fixture,threshold):
                full += 1
                rows.setdefault((vector,budget), (str(fixture),threshold,op))
    setup = perf_counter() - start
    start = perf_counter()
    for name, weights in [
        ('nonnegative', product(range(3), repeat=6)),
        ('signed ranks', ((a,b,c,d,e,f) for a,e,f in product(range(3),repeat=3)
                         for b,c,d in product(range(-2,3), repeat=3)))]:
        weights = [w for w in weights if any(w)]
        checked = []
        for w in weights:
            bad = next(((row,cost) for row,cost in rows if sum(a*b for a,b in zip(row,w)) > cost), None)
            if bad is None:
                checked.append(w)
        elapsed = perf_counter()-start
        print(name,len(weights),len(checked),f'{elapsed:.4f}s',f'{len(weights)/elapsed:.0f}/s')
        print(checked)
        start = perf_counter()
    print('setup',round(setup,4),'s','transitions',full,'distinct rows',len(rows),
          'repeated rows',full-len(rows),'fixtures',len(fixtures))
