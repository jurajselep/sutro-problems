"""Check the common-image obstruction for the saved endpoint matching over GF(2)."""
import json
from itertools import combinations
from pathlib import Path

WORK = Path(__file__).resolve().parent
INVERSE = [0, 1, 9, 14, 13, 11, 7, 6, 15, 2, 12, 5, 10, 4, 3, 8]


def reduce_vector(vector, basis):
    for index in sorted(basis, reverse=True):
        if vector & (1 << index):
            vector ^= basis[index]
    return vector


def visible(char, tag):
    return (char & tag).bit_count() % 2 == 1


def main():
    graph = json.loads((WORK / "matched.json").read_text())
    vertices, edges = graph["vertices"], graph["edges"]
    attached = [[] for _ in vertices]
    for left, right, tag in edges:
        assert left != right
        attached[left].append(tag)
        attached[right].append(tag)
    assert all(sorted(tags) == sorted(other) for tags, other in zip(vertices, attached))
    chars = range(1, 16)
    leaves = [v for v, tags in enumerate(vertices) if len(tags) == 1]
    ranks, active, allowed = {}, {}, {}
    for char in chars:
        rows = [0] * len(vertices)
        for left, right, tag in edges:
            if visible(char, tag):
                rows[left] ^= 1 << right
                rows[right] ^= 1 << left
        basis = {}
        for row in rows:
            reduced = reduce_vector(row, basis)
            if reduced:
                basis[reduced.bit_length() - 1] = reduced
        ranks[char] = len(basis)
        active[char] = sum(any(visible(char, tag) for tag in tags) for tags in vertices)
        allowed[char] = [v for v in leaves if visible(char, vertices[v][0])
                         and reduce_vector(1 << v, basis) != 0]
    assert list(ranks.values()) == graph["ranks"] == [32] * 15
    requirements = {}
    for tag in sorted({vertices[v][0] for v in leaves}):
        visible_chars = [f for f in chars if visible(f, tag)]
        triples = [fs for fs in combinations(visible_chars, 3)
                   if INVERSE[fs[0]] ^ INVERSE[fs[1]] ^ INVERSE[fs[2]] == 0]
        assert triples
        requirements[tag] = next(
            n for n in range(1, len(visible_chars) + 1)
            if any(all(set(triple).intersection(hit) for triple in triples)
                   for hit in combinations(visible_chars, n)))
    required = sum(requirements[vertices[v][0]] for v in leaves)
    possible = sum(map(len, allowed.values()))
    assert possible < required
    out = dict(products=len(edges), directions=len(vertices), leaves=len(leaves),
               ranks=ranks, active_directions=active, potential_exceptions=allowed,
               minimum_per_tag=requirements, required_failures=required,
               possible_failures=possible)
    (WORK / "common_image.json").write_text(json.dumps(out, indent=2) + "\n")
    print(f"{len(edges)} products, {len(leaves)} leaves: at most {possible} exceptions, "
          f"at least {required} required.")


if __name__ == "__main__":
    main()
