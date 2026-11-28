"""Exact inverse-relation demands from isolated physical edges."""
import itertools
import json
from collections import Counter
from pathlib import Path

INVERSE = [0, 1, 9, 14, 13, 11, 7, 6, 15, 2, 12, 5, 10, 4, 3, 8]
CHARS = range(1, 16)

def visible(f, t):
    return (f & t).bit_count() & 1

TRIPLES = [
    (fs, tuple(t for t in CHARS if all(visible(f, t) for f in fs)))
    for fs in itertools.combinations(CHARS, 3)
    if INVERSE[fs[0]] ^ INVERSE[fs[1]] ^ INVERSE[fs[2]] == 0
]

def rank(rows):
    basis = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i in basis:
                row ^= basis[i]
            else:
                basis[i] = row
                break
    return len(basis)

def audit(edges):
    degrees = Counter(v for u, v, t in edges) + Counter(u for u, v, t in edges)
    isolated = Counter(t for u,v,t in edges if degrees[u] == degrees[v] == 1)
    ranks = {}
    for f in CHARS:
        rows = [0] * (max(degrees) + 1)
        for u,v,t in edges:
            if visible(f,t):
                rows[u] ^= 1 << v
                rows[v] ^= 1 << u
        ranks[f] = rank(rows)
    violations = [
        dict(chars=fs, tags=ts, demand=sum(isolated[t] for t in ts),
             surplus=sum((ranks[f]-32)//2 for f in fs))
        for fs,ts in TRIPLES
        if sum(isolated[t] for t in ts) > sum((ranks[f]-32)//2 for f in fs)
    ]
    return dict(edges=edges, edge_tag_multiplicities=Counter(t for u,v,t in edges),
                star_multiplicities=Counter(','.join(map(str, sorted(t for u,v,t in edges
                    if k in (u,v)))) for k in degrees), isolated_tag_multiplicities=isolated,
                ranks=ranks, violations=violations)

if __name__ == '__main__':
    attempts = Path(__file__).resolve().parents[2]
    first = json.loads(next(attempts.glob('attempt_0149*/work/matched_barrier.json')).read_text())
    second = json.loads(next(attempts.glob('attempt_0153*/work/matched.json')).read_text())
    controls = [audit([(u,v,t) for t,u,v in first['edges']]), audit(second['edges'])]
    assert all(list(c['ranks'].values()) == [32]*15 for c in controls)
    print([(sum(c['isolated_tag_multiplicities'].values()), len(c['violations'])) for c in controls])
    Path(__file__).with_name('counterexamples.json').write_text(json.dumps(controls, indent=2)+'\n')
