"""Independent GF(4) elimination and characterization of the saved dual."""
from collections import Counter
from itertools import combinations
import json

from pfaffian_probe import ROOT, adjacency, components, target_and_classical


def multiply(a, b):
    value = 0
    if b & 1:
        value ^= a
    if b & 2:
        value ^= (a << 1) ^ (7 if a & 2 else 0)
    return value


def evaluate(tag, a, b):
    return (2 if (tag & a).bit_count() % 2 else 0) ^ ((tag & b).bit_count() % 2)


def rank(matrix):
    matrix = [row[:] for row in matrix]
    n = len(matrix)
    k = 0
    for col in range(n):
        selected = next((i for i in range(k, n) if matrix[i][col]), None)
        if selected is None:
            continue
        matrix[k], matrix[selected] = matrix[selected], matrix[k]
        pivot = matrix[k][col]
        inverse = next(i for i in range(1, 4) if multiply(i, pivot) == 1)
        for i in range(k + 1, n):
            if matrix[i][col]:
                scale = multiply(inverse, matrix[i][col])
                for j in range(col, n):
                    matrix[i][j] ^= multiply(scale, matrix[k][j])
        k += 1
    return k


def specialization(g, a, b):
    return [rank([[evaluate(g[u].get(v, 0), a, b) for v in block]
                  for u in block]) for block in components(g)]


def main():
    results = json.loads((ROOT / 'work/pfaffian_results.json').read_text())
    saved = next(r for r in results if r['separator'])
    archive = json.loads(next(ROOT.parent.glob('attempt_0262*/work/counterexamples.json')).read_text())
    case = archive['fresh_rank_only_counterexample']
    target, classical_edges = target_and_classical()
    classic = adjacency(classical_edges, 32)
    graph = adjacency(case['edges'], 46)
    # The constant coefficient of omega^a is one exactly when a is 0 or 2 mod 3.
    functional = {a + 32 * (16 - a) for a in range(17) if a % 3 in (0, 2)}
    assert functional == set(saved['separator'])
    assert len(functional.intersection(target)) % 2 == 1
    observed = []
    for a, b in combinations(range(1, 16), 2):
        if b > (a ^ b):
            continue
        separate = specialization(graph, a, b)
        reference = specialization(classic, a, b)
        observed.append((a, b, sum(separate), sum(reference)))
    assert len(observed) == 35
    print('GF(4) lines by (control rank, target rank):', sorted(Counter(
        (rank_graph, rank_target) for _, _, rank_graph, rank_target in observed).items()))
    print('Extracted separating line (a,b)=(1,2) rank by component:',
          specialization(graph, 1, 2))
    print('Lines with control rank < target rank:',
          [row for row in observed if row[2] < row[3]])
    assert next(row for row in observed if row[:2] == (1, 2)) == (1, 2, 30, 32)


if __name__ == '__main__':
    main()
