"""Check both scalar compression rank bounds on every GF(16) projective point."""
from itertools import product
import json

from block_probe import ROOT, gf_mul

MUL = [[gf_mul(a, b) for b in range(16)] for a in range(16)]
INV = [0] + [MUL[a].index(1) for a in range(1, 16)]
POWERS = (
    (1, 2, 4, 8),
    (1, 4, 3, 12),
    (1, 3, 5, 15),
    (1, 5, 2, 10),
)
assert all([1, a, MUL[a][a], MUL[a][MUL[a][a]]] == list(row)
           for row in POWERS for a in [row[1]])
assert {row[1] for row in POWERS} == {2, 4, MUL[4][4], MUL[MUL[4][4]][MUL[4][4]]}


def evaluate(weights, coefficient_mask):
    result = 0
    for i, weight in enumerate(weights):
        if coefficient_mask >> i & 1:
            result ^= weight
    return result


def rank(rows):
    pivots = {}
    for row in rows:
        for j, value in enumerate(row):
            if not value:
                continue
            if j not in pivots:
                pivots[j] = [MUL[INV[value]][x] for x in row]
                break
            row = [a ^ MUL[value][b] for a, b in zip(row, pivots[j])]
    return len(pivots)


def components(edges):
    remaining = set(range(len(edges)))
    while remaining:
        ids = {remaining.pop()}
        vertices = set(edges[next(iter(ids))][:2])
        while matches := {i for i in remaining if vertices.intersection(edges[i][:2])}:
            ids.update(matches)
            remaining.difference_update(matches)
            for i in matches:
                vertices.update(edges[i][:2])
        lookup = {v: i for i, v in enumerate(sorted(vertices))}
        yield len(vertices), [(lookup[u], lookup[v], t) for u, v, t in (edges[i] for i in ids)]


def graph_rank(blocks, weights):
    total = 0
    for size, edges in blocks:
        rows = [[0] * size for _ in range(size)]
        for u, v, tag in edges:
            rows[u][v] ^= weights[tag]
            rows[v][u] ^= weights[tag]
        total += rank(rows)
    return total


def main():
    previous = next(ROOT.parent.glob("attempt_0405_*/work/witt_results.json"))
    aligned = next(g for g in json.loads(previous.read_text()) if g["name"] == "target-aligned cycle spread")
    split = json.loads((ROOT / "work/separation_results.json").read_text())[0]
    results = []
    for graph in (aligned, split):
        blocks = list(components(graph["edges"]))
        violations = []
        for leading in range(4):
            for rest in product(range(16), repeat=3-leading):
                point = (0,) * leading + (1,) + rest
                weights = [evaluate(point, mask) for mask in range(16)]
                graph_r = graph_rank(blocks, weights)
                target_r = 8 * sum(MUL[point[0]][row[0]] ^ MUL[point[1]][row[1]]
                                   ^ MUL[point[2]][row[2]] ^ MUL[point[3]][row[3]] != 0
                                   for row in POWERS)
                upper = target_r + 2 * (graph["directions"] - 32)
                if not target_r <= graph_r <= upper:
                    violations.append([point, graph_r, target_r, upper])
        print(graph["name"], len(violations), violations[:3], flush=True)
        results.append(dict(name=graph["name"], observed=4369, violations=violations))
    (ROOT / "work/scalar_projective.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
