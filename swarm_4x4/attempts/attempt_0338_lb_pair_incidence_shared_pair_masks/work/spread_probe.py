"""Check the prior leaf-free graph and a spread aligned to the target pencil."""
from collections import Counter
from itertools import combinations
import json

from line_probe import specialization
from pfaffian_probe import ROOT, adjacency, test, target_and_classical


def times_x(t):
    return ((t << 1) & 15) ^ (3 if t & 8 else 0)


def prior_planes():
    used = set()
    for a in range(1, 16):
        if a not in used:
            b = times_x(times_x(a)) ^ times_x(a)
            used.update((a, b, a ^ b))
            yield (a, b)


def spread_graph(planes):
    assert sorted(t for a, b in planes for t in (a, b, a ^ b)) == list(range(1, 16))
    return [(4 * i + j, 4 * i + (j + 1) % 4, tag)
            for i, (a, b) in enumerate(planes * 2)
            for j, tag in enumerate((a, b, a, a ^ b))]


def main():
    target, classical = target_and_classical()
    reference = adjacency(classical, 32)
    lines = [(a, b) for a, b in combinations(range(1, 16), 2) if b < (a ^ b)]
    ranks = {(a, b): sum(specialization(reference, a, b)) for a, b in lines}
    assert Counter(ranks.values()) == {16: 5, 32: 30}
    aligned = []
    for (a, b), r in ranks.items():
        if r == 16:
            orthogonal = [t for t in range(1, 16)
                          if (t & a).bit_count() % 2 == (t & b).bit_count() % 2 == 0]
            assert len(orthogonal) == 3
            aligned.append(tuple(orthogonal[:2]))
    results = []
    for name, planes in [('attempt 275 leaf-free cycle spread', list(prior_planes())),
                         ('target-aligned cycle spread', aligned)]:
        edges = spread_graph(planes)
        result = test(name, edges, 40, target)
        graph = adjacency(edges, 40)
        result['gf4_violations'] = [(a, b, r, ranks[a, b]) for a, b in lines
                                    if (r := sum(specialization(graph, a, b))) < ranks[a, b]]
        result['planes'] = planes
        print(name, 'GF(4) lines violating rank:', result['gf4_violations'], flush=True)
        results.append(result)
    (ROOT / 'work/spread_results.json').write_text(json.dumps(results, indent=2) + '\n')


if __name__ == '__main__':
    main()
