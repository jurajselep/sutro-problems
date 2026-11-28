"""Joint cut rank with the exact product-free shadow of each pure suffix read."""
from collections import Counter
from pathlib import Path
import sys

sys.dont_write_bytecode = True
from tagged_cut import build, rank_mod, TIERS

def pack(l, q):
    return l | q << 32

def check(path):
    cost, states, args, kinds, dest, quad, outputs, linear = build(path, with_linear=True)
    best = {s: [0,0,0] for s in TIERS}
    strict = Counter()
    critical = []
    for cut, state in enumerate(states):
        memory = {v: quad[v] for v in state.values()}
        linear_rows, ordinary_rows, shadow_rows, products = [], [], [], []
        crossing = set()
        for j in range(cut+1, len(args)+1):
            use = args[j]
            for v,a in use:
                if v <= cut:
                    crossing.add((a,v))
                if not quad[v]:
                    linear_rows.append(linear[v])
                    ordinary_rows.append(linear[v])
                    shadow_rows.append(pack(linear[v], memory[v]))
            if kinds[j] == 'mul':
                memory[j] = 0
                products.append(pack(0,quad[j]))
            elif kinds[j] == 'copy':
                memory[j] = memory[use[0][0]]
            else:
                memory[j] = memory[use[0][0]] ^ memory[use[1][0]]
        for v in outputs:
            if v <= cut:
                crossing.add((dest[v],v))
            ordinary_rows.append(pack(0, quad[v]))
            shadow_rows.append(pack(0, memory[v]))
        shadow_width = rank_mod([], shadow_rows)
        ordinary_width = rank_mod(products, ordinary_rows)
        assert shadow_width >= ordinary_width
        lrank = rank_mod([],linear_rows)
        qrank = rank_mod([], [memory[v] for v in outputs])
        assert shadow_width == lrank + qrank
        if lrank == 32:
            critical[:] = [cut, ordinary_width, shadow_width, 0, 0]
        for s in TIERS:
            free = [pack(linear[v],quad[v]) for a,v in crossing if a <= s]
            actual = sum(a>s for a,v in crossing)
            exact = rank_mod(free, shadow_rows)
            old = rank_mod(products + free, ordinary_rows)
            assert old <= exact <= actual
            prefix = sum(a>s for j in range(1,cut+1) for _,a in args[j])
            strict[s] += exact > old
            if s == 25 and lrank == 32:
                critical[3:] = [old, exact]
            best[s] = [max(x, prefix + y) for x,y in zip(best[s], (old,exact,actual))]
    print(path.name, cost, 'critical(cut,widths old/exact,R25 cut old/exact)', critical,
          'strict', dict(strict), 'peak(prefix+old, prefix+exact, prefix+actual)', best)

if __name__ == '__main__':
    for path in map(Path,sys.argv[1:]):
        check(path)
