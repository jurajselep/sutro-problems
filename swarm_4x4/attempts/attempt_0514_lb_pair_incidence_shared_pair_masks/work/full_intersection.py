"""Exact binary common-image tests, retaining slot tags and multiplicities."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parent.parent
INVERSES = [0, 1, 9, 14, 13, 11, 7, 6, 15, 2, 12, 5, 10, 4, 3, 8]
TRIPLES = [t for t in combinations(range(1, 16), 3)
           if INVERSES[t[0]] ^ INVERSES[t[1]] ^ INVERSES[t[2]] == 0]


def insert(basis, word, lift):
    while word:
        pivot = word.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = (word, lift)
            return None
        row, operation = basis[pivot]
        word ^= row
        lift ^= operation
    return lift


def resolve(basis, word):
    lift = 0
    while word:
        pivot = word.bit_length() - 1
        if pivot not in basis:
            return None
        row, operation = basis[pivot]
        word ^= row
        lift ^= operation
    return lift


def intersection(left, right):
    basis = dict(right)
    common = []
    for index, (word, _) in enumerate(left.values()):
        dependence = insert(basis, word, 1 << index)
        if dependence is not None:
            common.append(dependence)
    return [xor_values(word for i, (word, _) in enumerate(left.values())
                       if code & (1 << i)) for code in common]


def xor_values(words):
    result = 0
    for word in words:
        result ^= word
    return result


def image(columns):
    basis = {}
    for i, v in enumerate(columns):
        insert(basis, v, 1 << i)
    return basis


def as_basis(words):
    basis = {}
    for word in words:
        insert(basis, word, 0)
    return basis


def visible(f, tag):
    return (f & tag).bit_count() % 2


def audit(n, edges):
    stars = [[] for _ in range(n)]
    for i, j, tag in edges:
        assert i != j
        stars[i].append(tag)
        stars[j].append(tag)
    images, matrices = {}, {}
    for f in range(1, 16):
        columns = [0] * n
        for i, j, tag in edges:
            if visible(f, tag):
                columns[i] ^= 1 << j
                columns[j] ^= 1 << i
        matrices[f] = columns
        images[f] = image(columns)
    leaves = [i for i, tags in enumerate(stars) if len(tags) == 1 and tags[0]]
    results = []
    for triple in TRIPLES:
        a, b, c = triple
        # Intersection reduction uses zero right-hand lifts so the carried
        # coefficients identify only the inserted left-hand vectors.
        common = intersection(images[a], as_basis(w for w, _ in images[b].values()))
        common = intersection(as_basis(common), as_basis(w for w, _ in images[c].values()))
        lifted = [xor_values(resolve(images[f], w) for f in triple) for w in common]
        rows = [sum(((lift & w).bit_count() % 2) << j for j, w in enumerate(common))
                for lift in lifted]
        for i, row in enumerate(rows):
            assert not (row >> i & 1)
            assert all((row >> j & 1) == (rows[j] >> i & 1) for j in range(len(rows)))
        defect = len(as_basis(rows))
        budget = sum(len(images[f]) - 32 for f in triple)
        if defect > budget:
            representatives = set()
            for u in leaves:
                if all(visible(f, stars[u][0]) and resolve(images[f], 1 << u) is not None
                       for f in triple):
                    v = matrices[a][u].bit_length() - 1
                    representatives.add(tuple(sorted((u, v))))
            i = next(i for i, row in enumerate(rows) if row)
            j = (rows[i] & -rows[i]).bit_length() - 1
            pair = [common[i], common[j]]
            preimages = [[resolve(images[f], w) for w in pair] for f in triple]
            assert all(xor_values(col for k, col in enumerate(matrices[f]) if lift >> k & 1) == w
                       for f, ls in zip(triple, preimages) for w, lift in zip(pair, ls))
            assert xor_values((ls[0] & pair[1]).bit_count() % 2 for ls in preimages) == 1
            results.append(dict(selectors=triple, rank=defect, budget=budget,
                                leaf_rank_lower_bound=2*len(representatives),
                                common_basis=common, form_rows=rows,
                                witness_pair=pair, preimages=preimages))
    return dict(products=len(edges), directions=n, edges=edges,
                exact_edge_multiplicities=[[list(key), count] for key, count in sorted(
                    Counter((min(u, v), max(u, v), t) for u, v, t in edges).items())],
                tag_multiplicities=sorted(Counter(t for _, _, t in edges).items()),
                star_multiplicities=[[key, count] for key, count in sorted(
                    Counter(tuple(sorted(v)) for v in stars).items())],
                ranks=[len(images[f]) for f in range(1, 16)], violations=results)


def read_archive(attempt, name):
    return json.loads(next(ARCHIVE.glob(f"attempt_{attempt:04}_*/work/{name}")).read_text())


def main():
    first = read_archive(149, "matched_barrier.json")
    second = read_archive(153, "matched.json")
    controls = {
        "149": audit(50, [(u, v, tag) for tag, u, v in first["edges"]]),
        "153": audit(50, second["edges"]),
        "390-rewire": audit(46, read_archive(390, "rewired_counterexample.json")["edges"]),
    }
    # On four identical bipartite blocks, use multiplication by f in
    # GF(16), with modulus x^4+x+1, as the off-diagonal target.
    def shift(x):
        return (x << 1) ^ (19 if x & 8 else 0)
    tags = [[xor_values((1 << b) for b in range(4)
                        if ((1 << b, shift(1 << b), shift(shift(1 << b)),
                             shift(shift(shift(1 << b))))[j] >> i) & 1)
             for j in range(4)] for i in range(4)]
    controls["classical"] = audit(32, [(4*k+i, 16+4*k+j, tags[i][j])
                                        for k in range(4) for i in range(4) for j in range(4)])
    assert controls["classical"]["ranks"] == [32] * 15
    assert not controls["classical"]["violations"]
    assert all(controls[name]["ranks"] == [32] * 15 for name in ("149", "153"))
    (HERE / "counterexamples.json").write_text(json.dumps(controls, indent=2) + "\n")
    for name, result in controls.items():
        bad = result["violations"]
        print(name, "rank range", min(result["ranks"]), max(result["ranks"]),
              "violated", len(bad), "of", len(TRIPLES),
              "without available leaf witness", sum(v["leaf_rank_lower_bound"] == 0 for v in bad))


if __name__ == "__main__":
    main()
