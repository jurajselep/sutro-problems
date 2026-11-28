"""Replay exact common-image ranks, including all non-isolated leaves."""
import json
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random

from isolated import CHARS, TRIPLES, audit, rank, visible

def solve(basis, x):
    """Return an exact preimage of x, if x is in the image."""
    preimage = 0
    while x:
        index = x.bit_length() - 1
        if index not in basis:
            return None
        image, lift = basis[index]
        x ^= image
        preimage ^= lift
    return preimage

def char_data(edges, f, direction_count):
    columns = [0] * direction_count
    degrees = Counter()
    for u, v, t in edges:
        if visible(f, t):
            columns[u] ^= 1 << v
            columns[v] ^= 1 << u
            degrees.update((u, v))
    basis = {}
    for i, col in enumerate(columns):
        lift = 1 << i
        while col:
            index = col.bit_length() - 1
            if index not in basis:
                basis[index] = (col, lift)
                break
            other, old_lift = basis[index]
            col ^= other
            lift ^= old_lift
    return basis, len(degrees) - len(basis), sum(max(d - 2, 0) for d in degrees.values())

def inspect(edges):
    directions = max(max(u, v) for u, v, _ in edges) + 1
    degrees = Counter(k for u, v, _ in edges for k in (u, v))
    stars = [[t for u,v,t in edges if k in (u,v)] for k in range(directions)]
    chosen = [(u if degrees[u] == 1 else v, v if degrees[u] == 1 else u, t)
              for u,v,t in edges if t and (degrees[u] == 1 or degrees[v] == 1)]
    by_char = {f: char_data(edges, f, directions) for f in CHARS}
    lifts = {f: {u: solve(basis, 1 << u) for u in range(directions)}
             for f, (basis, _, _) in by_char.items()}
    misses = {f: [u for u,v,t in chosen if visible(f,t) and lifts[f][u] is None]
              for f in CHARS}
    for f in CHARS:
        _, nullity, branch = by_char[f]
        assert len(misses[f]) <= 2*nullity + branch
    S = 0
    B = 0
    C = sum(item[2] for item in by_char.values())
    for tags in stars:
        d = len(tags)
        b = max(0, d-2)
        z = tags == [0]
        selected = [sum(visible(f,t) for t in tags) for f in CHARS]
        slack = 4 + 4*d - sum(k > 0 for k in selected) - 2*b - 8*z
        assert slack >= 0
        assert sum(max(0,k-2) for k in selected) <= 4*b+2*slack
        B += b
        S += slack
    assert C <= 4*B+2*S
    violations = []
    lost = 0
    good_total = 0
    for chars, tags in TRIPLES:
        active = [(u,v) for u,v,t in chosen if t in tags]
        good = [(u,v) for u,v in active if all(lifts[f][u] is not None for f in chars)]
        lost += len(active) - len(good)
        good_total += len(good)
        coords = [k for pair in good for k in pair]
        assert len(coords) == len(set(coords))
        rows = [
            sum((sum((lifts[f][u] >> v) & 1 for f in chars) & 1) << j
                for j,v in enumerate(coords))
            for u in coords
        ]
        demand = rank(rows)
        assert demand == 2*len(good)
        surplus = sum(len(by_char[f][0])-32 for f in chars)
        if demand > surplus and all(len(by_char[f][0]) >= 32 for f in chars):
            violations.append(dict(chars=chars, chosen=good, restricted_sum_rank=demand,
                                   rank_surplus=surplus))
    U = sum(map(len, misses.values()))
    assert 4*len(chosen) == good_total+lost and lost <= 2*U
    return dict(chosen=chosen, misses=misses, violations=violations, branch=B, slack=S)

def main():
    path = Path(__file__).with_name('counterexamples.json')
    controls = json.loads(path.read_text())
    data = []
    for control in controls:
        check = inspect(control['edges'])
        assert check['violations']
        data.append(dict(**control, all_leaf_replay=check))
    def tag(i,j):
        # Multiplication by x sends bit i to ((x << i) mod x^4+x+1).
        def coefficient(f):
            v = f
            for _ in range(j):
                v = (v << 1) ^ (19 if v & 8 else 0)
            return (v >> i) & 1
        return sum(coefficient(1 << k) << k for k in range(4))
    classical = [(4*i+k,16+4*k+j,tag(i,j)) for i,k,j in product(range(4), repeat=3)]
    assert list(audit(classical)['ranks'].values()) == [32]*15
    assert not inspect(classical)['violations']
    rng = Random(390)
    for _ in range(500):
        n = rng.randrange(2, 40)
        def edge():
            u, v = rng.sample(range(n), 2)
            return u, v, rng.randrange(16)
        # Cover every direction, while allowing repeats, zero tags and branches.
        edges = [(i-1, i, rng.randrange(16)) for i in range(1,n,2)]
        if n % 2:
            edges.append((n-2, n-1, rng.randrange(16)))
        edges += [edge() for _ in range(rng.randrange(40))]
        inspect(edges)
    Path(__file__).with_name('all_leaf_replay.json').write_text(json.dumps(data, indent=2)+'\n')
    print('all-leaf rank violations:', [len(c['all_leaf_replay']['violations']) for c in data])
    print('classical positive control passes; 500 randomized multigraph charge checks pass')

if __name__ == '__main__':
    main()
