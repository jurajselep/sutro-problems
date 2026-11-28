"""Replay actual addresses independently of the allocation model."""
from collections import Counter, defaultdict
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
import matmul

def inspect(path, thresholds):
    ir = path.read_text()
    cost = matmul.score_4x4(ir)
    lines = ir.splitlines()
    inputs = list(map(int, lines[0].split(',')))
    memory = dict(zip(inputs, range(32), strict=True))
    resident = {k: {u for a, u in memory.items() if a <= k} for k in thresholds}
    pending = {k: {} for k in thresholds}
    payments = defaultdict(list)
    last_demand = {}
    gaps = {k: set() for k in thresholds}
    products = Counter()
    for at, line in enumerate(lines[1:-1], 1):
        op, args = line.split()
        dst, *srcs = map(int, args.split(','))
        values = [memory[a] for a in srcs]
        if op == 'mul':
            assert all(u is not None for u in values)
            lhs, rhs = sorted(values)
            products[lhs, rhs] += 1
            for u in values:
                last_demand[u] = at
                for k in thresholds:
                    if u in pending[k]:
                        loss, restore = pending[k].pop(u)
                        assert u in resident[k] or all(a > k for a, w in zip(srcs, values) if w == u)
                        payments[k].append((u, loss, restore or at, at))
        memory[dst] = values[0] if op == 'copy' else None
        for k in thresholds:
            current = {u for a, u in memory.items() if a <= k and u is not None}
            for u in current - resident[k]:
                if u in pending[k]:
                    pending[k][u] = (pending[k][u][0], at)
            for u in resident[k] - current:
                pending[k][u] = (at, None)
                gaps[k].add((u, at))
            resident[k] = current
    assert products == Counter((4*i+k, 16+4*k+j) for i in range(4)
                               for j in range(4) for k in range(4))
    for k in thresholds:
        bad = any(at < last_demand.get(u, -1) for u, at in gaps[k])
        assert bad == bool(payments[k])
    return cost, dict(payments)

if __name__ == '__main__':
    for file in [HERE.parent / 'candidate' / 'best_4x4.ir', *sorted(HERE.glob('allocation-*.ir'))]:
        print(file.name, *inspect(file, (4, 9)))
