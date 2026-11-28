from itertools import combinations
from pathlib import Path

lines = Path('candidate/best_4x4.ir').read_text().splitlines()
inputs, outputs = (list(map(int, line.split(','))) for line in (lines[0], lines[-1]))
ops = [(kind, *map(int, args.split(','))) for kind, args in map(str.split, lines[1:-1])]
cuts = sorted(max(i for i, op in enumerate(ops, 1) if op[1] == a) for a in outputs)

# Track degree components over F2. The witness uses classical singleton products.
mem = {a: (1 << i, 0) for i, a in enumerate(inputs)}
product_ids = {}
states = [mem.copy()]
for kind, dst, *src in ops:
    x, q = mem[src[0]]
    if kind != 'copy':
        y, r = mem[src[1]]
        if kind == 'mul':
            assert x and y and x.bit_count() == y.bit_count() == 1 and not q and not r
            product = tuple(sorted((x, y)))
            x, q = 0, 1 << product_ids.setdefault(product, len(product_ids))
        else:
            x, q = x ^ y, q ^ r
    mem[dst] = x, q
    states.append(mem.copy())

def entering(lo, hi):
    seen = set()
    reads = set()
    for _, dst, *src in ops[lo:hi]:
        reads.update(set(src) - seen)
        seen.add(dst)
    return reads

def obligations(lo, hi, threshold):
    return [sum(a > threshold and bool(states[lo][a][d]) for a in entering(lo, hi))
            for d in range(2)]

for tier in [4, 9, 16, 25]:
    results = []
    for i, j in combinations(range(16), 2):
        a, b = cuts[i], cuts[j]
        parts = [obligations(lo, hi, tier) for lo, hi in [(0, a), (a, b), (b, len(ops))]]
        total = sum(map(sum, parts))
        results.append((total, i + 1, j + 1, parts))
    print(tier, 'pairs', len(results), 'min', min(results), 'max', max(results))
