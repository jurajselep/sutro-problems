"""Exact common inverse-pencil equations on pairs of adjacency image vectors."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import random
import re

ROOT = Path(__file__).resolve().parent
T = range(1, 16)
INV = (0, 1, 9, 14, 13, 11, 7, 6, 15, 2, 12, 5, 10, 4, 3, 8)


def indices(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def parity(word):
    return word.bit_count() % 2


def adjacency(n, edges, character):
    rows = [0] * n
    for a, b, tag in edges:
        if parity(tag & character):
            rows[a] ^= 1 << b
            rows[b] ^= 1 << a
    return rows


def push(pivots, row, value):
    """Return whether an augmented GF(2) row is consistent."""
    while row:
        key = row.bit_length()
        if key not in pivots:
            pivots[key] = row, value
            return True
        old, rhs = pivots[key]
        row ^= old
        value ^= rhs
    return value == 0


def basis_columns(rows):
    pivots = {}
    columns = []
    for i, row in enumerate(rows):
        count = len(pivots)
        push(pivots, row, 0)
        if len(pivots) > count:
            columns.append((row, i))
    return columns


def components(rows):
    unseen = {i for i, row in enumerate(rows) if row}
    while unseen:
        component = {unseen.pop()}
        pending = list(component)
        while pending:
            i = pending.pop()
            for j in indices(rows[i]):
                if j in unseen:
                    unseen.remove(j)
                    component.add(j)
                    pending.append(j)
        yield component


def wedge(u, v):
    # Variable for each unordered pair is placed at its larger index's row.
    word = 0
    for i in indices(u | v):
        low = (1 << i) - 1
        coefficients = (u & low if v >> i & 1 else 0) ^ (v & low if u >> i & 1 else 0)
        word ^= coefficients << (i * (i - 1) // 2)
    return word


def check(n, edges):
    rows = {f: adjacency(n, edges, f) for f in T}
    bases = {f: basis_columns(a) for f, a in rows.items()}
    ranks = [len(bases[f]) for f in T]
    active = [sum(bool(x) for x in rows[f]) for f in T]
    stars = [[] for _ in range(n)]
    for a, b, t in edges:
        stars[a].append(t)
        stars[b].append(t)
    leaves = [i for i, tags in enumerate(stars) if len(tags) == 1 and tags[0]]
    per_char = []
    for f, rank in zip(T, ranks):
        blockers = 0
        for block in components(rows[f]):
            alive_leaves = sum(i in block for i in leaves)
            defect = len(block) - len(basis_columns([rows[f][i] for i in block]))
            if defect or rank != 32:
                blockers += alive_leaves
        per_char.append(blockers)
    result = dict(products=len(edges), directions=n, ranks=ranks, active=active, leaves=len(leaves),
                  tag_multiplicity=dict(sorted(Counter(t for _, _, t in edges).items())),
                  star_multiplicity={','.join(map(str, t)): k
                                     for t, k in sorted(Counter(tuple(sorted(s)) for s in stars).items())},
                  component_leaf_failure_capacity=per_char)
    offsets = n * (n - 1) // 2
    pivots = {}
    examined = 0
    for f, rank in zip(T, ranks):
        if rank != 32:
            continue
        for (u, i), (v, j) in combinations(bases[f], 2):
            coef = wedge(u, v)
            equation = sum(coef << (offsets * k) for k in indices(INV[f]))
            value = u >> j & 1
            assert value == (v >> i & 1)
            examined += 1
            if not push(pivots, equation, value):
                return dict(result, common_image_consistent=False, first_conflicting_character=f,
                            equations_examined=examined, coefficient_rank=len(pivots))
    return dict(result, common_image_consistent=True, equations_examined=examined,
                coefficient_rank=len(pivots))


def target_edges():
    # The actual four character basis matrices from the candidate Lean source.
    source = (ROOT.parent / 'candidate/lean/Matmul4x4/Proofs/LeafCharacterInverses.lean').read_text()
    entries = re.findall(r'#\[([\d, ]+)\]', source.split('private def inverseCols')[0])
    rows = [list(map(int, entry.split(','))) for entry in entries]
    return [(i, j, tag) for i, j in combinations(range(32), 2)
            if (tag := sum(((rows[1 << k][i] >> j) & 1) << k for k in range(4)))]


def without_leaves(n, edges):
    # One elementary congruence grows a leaf row using a disjoint row.
    degree = Counter(i for a, b, _ in edges for i in (a, b))
    u = min(i for i, d in degree.items() if d == 1)
    adj = [set() for _ in range(n)]
    for a, b, _ in edges:
        adj[a].add(b)
        adj[b].add(a)
    options = [k for k in range(n) if k != u and degree[k] >= 2
               and not (adj[k] & adj[u]) and u not in adj[k]]
    k = random.Random(211).choice(options)
    columns = [1 << i for i in range(n)]
    columns[k] ^= 1 << u
    tags = {}
    for a, b, tag in edges:
        for i in indices(columns[a]):
            for j in indices(columns[b]):
                if i != j:
                    pair = tuple(sorted((i, j)))
                    tags[pair] = tags.get(pair, 0) ^ tag
    return [(i, j, t) for (i, j), t in sorted(tags.items()) if t]


def main():
    results = {}
    for attempt, filename, order in [(149, 'matched_barrier.json', (1, 2, 0)),
                                     (153, 'matched.json', (0, 1, 2))]:
        source = next(ROOT.parent.parent.glob(f'attempt_{attempt:04d}_*')) / 'work' / filename
        data = json.loads(source.read_text())
        edges = [tuple(edge[i] for i in order) for edge in data['edges']]
        result = check(50, edges)
        assert result['ranks'] == [32] * 15 and not result['common_image_consistent']
        results[str(attempt)] = dict(result, edges=edges)
        if attempt == 153:
            control = without_leaves(50, edges)
            # Peel remaining physical leaves by assigning new coordinate labels
            # via invertible congruences chosen deterministically below.
            while any(n == 1 for n in Counter(i for a, b, _ in control for i in (a, b)).values()):
                control = without_leaves(50, control)
            transformed = check(50, control)
            assert transformed['ranks'] == [32] * 15 and transformed['leaves'] == 0
            assert not transformed['common_image_consistent']
            results['congruence_control'] = dict(transformed, edges=control)
    control = target_edges()
    result = check(32, control)
    assert result['ranks'] == [32] * 15 and result['common_image_consistent']
    results['actual_pencil'] = dict(result, edges=control)
    (ROOT / 'tagged_witnesses.json').write_text(json.dumps(results, indent=2) + '\n')
    for name, entry in results.items():
        print(name, {k: entry[k] for k in ('products', 'leaves', 'ranks',
              'common_image_consistent', 'equations_examined', 'coefficient_rank')})


if __name__ == '__main__':
    main()
