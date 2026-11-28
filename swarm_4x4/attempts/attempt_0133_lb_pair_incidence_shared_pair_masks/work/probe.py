from fractions import Fraction
from itertools import combinations
from math import lcm
from random import Random
import json
from pathlib import Path

def rank(vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            top = vector.bit_length()
            if top not in pivots:
                pivots[top] = vector
                break
            vector ^= pivots[top]
    return len(pivots)

def multiply(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a = (a << 1) ^ (19 if a & 8 else 0)
    return value

def powers(a):
    result = [1]
    for _ in range(14):
        result.append(multiply(result[-1], a))
    return result

def active(f, tag):
    return (f & tag).bit_count() % 2

def profile(directions, edges):
    witnesses = []
    for f in range(1, 16):
        selected = [(u, v) for u, v, tag in edges if active(f, tag)]
        vertices = sorted({i for pair in selected for i in pair})
        rows = [0] * 32
        for u, v in selected:
            a, b = directions[u], directions[v]
            for i in range(32):
                rows[i] ^= (b if a >> i & 1 else 0) ^ (a if b >> i & 1 else 0)
        witnesses.append([len(selected), len(vertices), rank(directions[i] for i in vertices), rank(rows)])
    return witnesses

def weights_check(rows):
    rng = Random(133)
    for _ in range(1000):
        weights = [Fraction(rng.randrange(1, 51), rng.randrange(1, 51)) for _ in rows]
        denominator = lcm(*(w.denominator for w in weights))
        integers = [int(w * denominator) for w in weights]
        assert len(set(integers)) > 1
        for column in (1, 2, 3):
            assert sum(w * (r[column] - 32) for w, r in zip(integers, rows)) == 0

def build():
    # Search a cyclic column representation for the isolated-edge supports.
    power_table = {t: powers(t) for t in range(1, 16)}
    for i, j in combinations(range(1, 15), 2):
        columns = {t: (p[i] | p[j] << 4) for t, p in power_table.items()}
        if all(rank(columns[t] for t in columns if active(f, t)) == 8 for f in columns):
            break
    else:
        return
    print('Isolated-edge column exponents:', i, j)
    directions = []
    edges = []
    for tag, col in columns.items():
        start = len(directions)
        directions.extend((col, col << 8))
        edges.append((start, start + 1, tag))
    spread = ((1, 2, 3), (4, 8, 12), (5, 10, 15), (6, 11, 13), (7, 9, 14))
    for group, (a, b, c) in enumerate(spread):
        start = len(directions)
        for k in range(4):
            mask = 1 << (4 * group + k) if group < 4 else 0x1111 << k
            directions.append(mask << 16)
        edges.extend((start + k, start + (k + 1) % 4, tag)
                     for k, tag in enumerate((a, b, c, b)))
    return directions, edges

def quotient_reducer(vectors):
    pivots = {}
    for v in vectors:
        for bit in sorted(pivots, reverse=True):
            if v & (1 << bit):
                v ^= pivots[bit]
        assert v
        pivots[v.bit_length() - 1] = v
    return sorted(pivots.items(), reverse=True)

def reduce_word(v, pivots):
    for bit, row in pivots:
        if v & (1 << bit):
            v ^= row
    return v

def splice_cycle(directions, edges):
    """Replace the three isolated edges in one tag plane with one cycle."""
    plane = (1, 2, 3)
    keep = [i for i in range(len(directions)) if i >= 6]
    index = {old: new for new, old in enumerate(keep)}
    retained = [(index[u], index[v], t) for u, v, t in edges if u in index]
    assert len(retained) == 32
    quotients = []
    for f in range(1, 16):
        if any(active(f, t) for t in plane):
            remaining = [directions[i] for u, v, t in edges[3:15] if active(f,t)
                         for i in (u,v)]
            assert len(remaining) == 12
            quotients.append(quotient_reducer(remaining))

    # A common complement can mix the two eight-dimensional halves.
    rng = Random(133)
    for _ in range(100):
        basis = []
        spans = [{0} for _ in quotients]
        for count in (100, 100, 1000, 20000):
            for _ in range(count):
                v = rng.randrange(1, 1 << 16)
                residuals = [reduce_word(v, q) for q in quotients]
                if all(r not in span for r, span in zip(residuals, spans)):
                    basis.append(v)
                    spans = [span | {x ^ r for x in span} for r, span in zip(residuals, spans)]
                    break
            else:
                break
        if len(basis) == 4:
            start = len(keep)
            patched = retained + [(start+k, start+(k+1)%4, t)
                                  for k,t in enumerate((1,2,3,2))]
            print('Common complement basis:', basis)
            return [directions[i] for i in keep] + basis, patched
    raise AssertionError('No common complement found')

def check_assignment(directions, edges, products, distinct):
    assert len(set(directions)) == len(directions) == distinct
    assert len(edges) == len({tuple(sorted((u, v))) for u, v, _ in edges}) == products
    rows = profile(directions, edges)
    assert all(row[1:] == [32, 32, 32] for row in rows)
    print("Active edge counts:", [row[0] for row in rows])
    weights_check(rows)
    print(f'P={products} D={distinct}; all 15 characters give support size and ranks 32')
    return dict(directions=directions, edges=edges, profiles=rows)

if __name__ == '__main__':
    assignment = build()
    if assignment is None:
        raise SystemExit('No cyclic representation found')
    witness35 = check_assignment(*assignment, 35, 50)
    witness36 = check_assignment(*splice_cycle(*assignment), 36, 48)
    Path('work/witness.json').write_text(json.dumps(witness35, indent=2) + '\n')
    Path('work/witness36.json').write_text(json.dumps(witness36, indent=2) + '\n')
    print('1000 sampled rational duals per assignment, exact integer slack zero for every row family')
