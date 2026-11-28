"""Replay critical cuts and classify the annihilator by input side."""
import sys
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(next(Path('..').glob('attempt_0098_*/work')).resolve()))
from dependency_paths import bits, build, insert

def critical(path):
    cost, states, args, kinds, dest, quad, ends, linear = build(path, with_linear=True)
    rows = {}
    for j in reversed(args):
        prior = rows.copy()
        for v, _ in args[j]:
            if not quad[v]:
                insert(rows, linear[v])
        if len(rows) == 32:
            break
    free = sorted(set(range(1, 33)) - prior.keys())
    duals = []
    for k in free:
        dual = 1 << (k-1)
        for i, row in sorted(prior.items()):
            assert row.bit_length() == i
            if (dual & row).bit_count() % 2:
                dual ^= 1 << (i-1)
        duals += [d ^ dual for d in duals] + [dual]
    assert 0 < len(duals) <= 3
    def values(z):
        a = [[(z >> (4*i+k)) & 1 for k in range(4)] for i in range(4)]
        b = [[(z >> (16+4*k+j)) & 1 for j in range(4)] for k in range(4)]
        im = {}
        for i in range(4):
            for j in range(4):
                insert(im, sum(a[i][k] << (16+4*k+j) for k in range(4)) |
                           sum(b[k][j] << (4*i+k) for k in range(4)))
        ra, rb = {}, {}
        for row in a:
            insert(ra, sum(v << i for i, v in enumerate(row)))
        for row in b:
            insert(rb, sum(v << i for i, v in enumerate(row)))
        assert len(im) == 16 - (4-len(ra))*(4-len(rb))
        return len(ra), len(rb), len(im)
    data = [values(z) for z in duals]
    read25 = sum(a > 25 for ops in args.values() for _,a in ops)
    read25 += sum(dest[v] > 25 for v in ends)
    print(path.name, cost, 'head', j, 'dual rank triples', data,
          'contraction-only width floor', 31+max(t[2] for t in data), 'R25', read25)
    return data

if __name__ == '__main__':
    for path in map(Path, sys.argv[1:]):
        critical(path)
