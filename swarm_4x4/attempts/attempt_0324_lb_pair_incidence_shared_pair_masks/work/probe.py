"""Exact census of fixed inverse functionals and rank-major cut masks."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json

CHARS = range(1, 16)

def dot(a, b):
    return (a & b).bit_count() % 2

def mul(a, b):
    product = 0
    while b:
        if b & 1:
            product ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 19
    return product

inv = [0] + [next(b for b in CHARS if mul(a, b) == 1) for a in CHARS]
seen = [sum(1 << f for f in CHARS if dot(f, t)) for t in range(16)]
failed = [[sum(1 << f for f in CHARS if dot(f, t) and not dot(l, inv[f]))
           for l in range(16)] for t in range(16)]
TEN_CUTS = (27388, 55154, 48526)

def ten_cut(q, major):
    return ((q & major) == 0 and q.bit_count() == 10
            and all((q & (a | b)).bit_count() <= 9 for a in seen for b in seen)
            and all((q & s).bit_count() <= 4 + (q & fail).bit_count()
                    for s, row in zip(seen, failed) for fail in row))

def census():
    hist = Counter()
    minimum = Counter(x.bit_count() for row in failed[1:] for x in row)
    assert min(minimum) == 2
    for h in (2, 3, 4):
        for fs in combinations(CHARS, h):
            major = sum(1 << f for f in fs)
            eligible = [t for t in CHARS if any(not (m & ~major) for m in failed[t])]
            ann = [f for f in CHARS if not any(dot(t, f) for t in eligible)]
            if h == 2 and len(ann) == 15:
                ann = list(range(1,8))
            if len(ann) in (7,15) and h < 4:
                q = sum(1 << f for f in ann)
                assert max((q & s).bit_count() for s in seen) <= (len(ann)+1)//2
                hist[h, len(ann)] += 1
            elif h == 4 and ann:
                hist[h, 'point'] += 1
            else:
                assert h == 4 or (h == 3 and len(ann) == 1)
                cuts = [q for q in TEN_CUTS if ten_cut(q, major)]
                assert cuts, (fs, eligible, ann)
                hist[h, 'ten'] += 1
    print('Failure multiplicities across 240 nonzero-tag functionals:', sorted(minimum.items()))
    print('Rank-major masks by chosen cut:', dict(hist))
    return hist

def arithmetic():
    maxima = {}
    for h in range(5):
        for b in range((12-2*h)//2 + 1):
            for z in range((12-2*h-2*b)//8 + 1):
                j = 12-2*h-2*b-8*z
                f = (2+b)*j
                n = 21-b
                margins = {0: {'leaf': f-(30+b-z)*2},
                           1: {'leaf': f-(30+b-z)},
                           2: {'seven': 7*n+4*f-224},
                           3: {'seven': 7*n+4*f-224,
                               'all': 15*n+8*f-480,
                               'ten': 204+5*n+b+(1+b)*j-320},
                           4: {'point': n+f-32,
                               'ten': 204+5*n+b+(1+b)*j-320}}[h]
                for cut, gap in margins.items():
                    maxima[h, cut] = max(maxima.get((h, cut), -1000), gap)
    assert max(maxima.values()) < 0
    print('Largest margin over required lower bound:', maxima)

def frequent_branch():
    """Check every tight profile and every possible background parity."""
    profiles = set()
    for h in range(5):
        for b in range(2, (15-2*h)//2+1):
            for z in range((15-2*h-2*b)//8+1):
                for j in range(16-2*h-2*b-8*z):
                    n, f = 20-b, (2+b)*j
                    caps = [f-2*(32+b-z), f-(32+b-z), 7*n+4*f-224,
                            max(7*n+4*f-224, 15*n+8*f-480,
                                208+5*n+b+(1+b)*j-320),
                            max(n+f-32, 208+5*n+b+(1+b)*j-320)]
                    if caps[h] >= 0:
                        profiles.add((h,b,j,z))
    assert profiles == {(1,2,9,0),(1,3,7,0),(2,2,7,0)}
    tight = [(h, b, j, (1+b)*j+1,
              32+b if h == 1 else (224-7*(20-b)+3)//4)
             for h,b,j,z in sorted(profiles)]
    assert all(cap < demand for h,b,j,cap,demand in tight)
    print('Tight frequent profiles (H,B,J,capacity,demand):', tight)

    monomials = seen[1:2] + [seen[t] for t in (2,4,8)] + [
        seen[a] & seen[b] for a,b in combinations((1,2,4,8),2)]
    quadratic = [0]
    for m in monomials:
        quadratic += [q ^ m for q in quadratic]
    assert len(set(quadratic)) == 1024
    all_chars = sum(1 << f for f in CHARS)
    min_weight = {k:min((q ^ (all_chars & ~(1 << dark))).bit_count()
                        for q in quadratic
                        for dark in ([0] if k == 4 else CHARS))
                  for k in (3,4)}
    assert min_weight == {3:2,4:3}
    print('Least odd characters with one branch of span 3 or 4:', min_weight)

def graph_info(edges):
    incident = [[] for _ in {v for a,b,t in edges for v in (a,b)}]
    for a,b,t in edges:
        assert a != b and 1 <= t < 16
        incident[a].append(t)
        incident[b].append(t)
    by_star = Counter(tuple(sorted(tags)) for tags in incident)
    leaves = {v for v,tags in enumerate(incident) if len(tags) == 1}
    ranks, active, capacities = [], [], []
    for f in CHARS:
        columns = [0] * len(incident)
        for a,b,t in edges:
            if dot(f,t):
                columns[a] ^= 1 << b
                columns[b] ^= 1 << a
        basis = {}
        def reduce(x):
            while x and (i := x.bit_length()-1) in basis:
                x ^= basis[i]
            return x
        for col in columns:
            if x := reduce(col):
                basis[x.bit_length()-1] = x
        ranks.append(len(basis))
        active.append(sum(any(dot(t,f) for t in tags) for tags in incident))
        capacities.append(sum(dot(incident[v][0],f) and reduce(1 << v) != 0 for v in leaves))
    return dict(edges=edges, edge_tag_multiplicities=Counter(t for _,_,t in edges),
                leaf_tag_multiplicities=Counter(incident[v][0] for v in leaves),
                star_multiplicities=[(tags,n) for tags,n in sorted(by_star.items())],
                ranks=ranks, active_counts=active, leaf_failure_capacity=capacities,
                required_failures=2*len(leaves))

def split_control(edges):
    """Split a bivalent endpoint without changing any slot tag."""
    incident = [[] for _ in range(50)]
    for i,(a,b,t) in enumerate(edges):
        incident[a].append(i)
        incident[b].append(i)
    hist, best, best_key = Counter(), None, None
    for v, ids in enumerate(incident):
        if len(ids) != 2:
            continue
        i = ids[0]
        a,b,t = edges[i]
        altered = list(edges)
        altered[i] = (50 if a == v else a, 50 if b == v else b, t)
        graph = graph_info(altered)
        assert min(graph['ranks']) >= 32
        majors = sum(r >= 34 for r in graph['ranks'])
        hist[majors] += 1
        key = (majors,sum(a-r for a,r in zip(graph['active_counts'],graph['ranks'])))
        if best_key is None or key < best_key:
            best_key, best = key, dict(graph, split_vertex=v, moved_slot=i)
    print('D=51 bivalent splits by rank-major count:', dict(sorted(hist.items())))
    return best

def archive():
    paths = [*Path('..').glob('attempt_0149_*/work/matched_barrier.json'),
             *Path('..').glob('attempt_0153_*/work/matched.json')]
    result = []
    for path in paths:
        graph = json.loads(path.read_text())
        edges = graph['edges']
        if "vertices" not in graph:
            edges = [(a, b, t) for t, a, b in edges]
        assert len(edges) == 36 and len({v for a,b,t in edges for v in (a,b)}) == 50
        info = graph_info(edges)
        assert info['ranks'] == [32]*15 and sum(info['leaf_failure_capacity']) == 14
        assert info['required_failures'] == 56
        result.append(dict(source=str(path), **info))
    assert len(result) == 2
    fresh = split_control(result[-1]['edges'])
    fresh.update(source='new split of attempt 153', products=36, directions=51)
    Path('work/counterexamples.json').write_text(json.dumps(result + [fresh], indent=2)+'\n')
    print('Archived rank-only graph capacities:', [sum(x['leaf_failure_capacity']) for x in result])

if __name__ == '__main__':
    census()
    arithmetic()
    frequent_branch()
    archive()
