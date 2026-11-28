"""Independently replay the archived rank-only controls and preserve their tagged inventories."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parent.parent
CHARACTERS = range(1, 16)
INVERSE = (0, 1, 9, 14, 13, 11, 7, 6, 15, 2, 12, 5, 10, 4, 3, 8)


def visible(character, tag):
    return (character & tag).bit_count() & 1


def remainder(word, pivots):
    while word:
        high = word.bit_length() - 1
        if high not in pivots:
            break
        word ^= pivots[high]
    return word


def replay(path, *, tag_first=False, archived=True):
    source = json.loads(path.read_text())
    edges = source["edges"]
    if tag_first:
        edges = [[left, right, tag] for tag, left, right in edges]
    vertices = 1 + max(max(left, right) for left, right, _ in edges)
    stars = [[] for _ in range(vertices)]
    for left, right, tag in edges:
        assert left != right and 1 <= tag <= 15
        stars[left].append(tag)
        stars[right].append(tag)
    assert all(stars)
    leaves = {v: tags[0] for v, tags in enumerate(stars) if len(tags) == 1}
    ranks, active, exceptions = [], [], []
    for f in CHARACTERS:
        rows = [0] * vertices
        for left, right, tag in edges:
            if visible(f, tag):
                rows[left] ^= 1 << right
                rows[right] ^= 1 << left
        pivots = {}
        for row in rows:
            residual = remainder(row, pivots)
            if residual:
                pivots[residual.bit_length() - 1] = residual
        ranks.append(len(pivots))
        active.append(sum(any(visible(f, tag) for tag in tags) for tags in stars))
        exceptions.append([v for v, tag in leaves.items()
                           if visible(f, tag) and remainder(1 << v, pivots)])
    recorded = source["ranks"]
    if isinstance(recorded, dict):
        recorded = [recorded[str(f)] for f in CHARACTERS]
    assert ranks == recorded and min(ranks) >= 32
    if archived:
        assert ranks == [32] * 15
    rank_32_characters = [f for f in CHARACTERS if ranks[f-1] == 32]
    min_failure = {
        tag: min(sum(visible(f, tag) and not visible(INVERSE[f], functional)
                     for f in rank_32_characters) for functional in range(16))
        for tag in set(leaves.values())
    }
    required = sum(min_failure[tag] for tag in leaves.values())
    capacity = sum(len(exceptions[f-1]) for f in rank_32_characters)
    assert capacity < required
    return {
        "archive": str(path.relative_to(ATTEMPTS)),
        "edges": edges,
        "products": len(edges),
        "directions": vertices,
        "edge_tag_multiplicities": sorted(Counter(tag for _, _, tag in edges).items()),
        "star_tag_multiplicities": sorted(Counter(tuple(sorted(s)) for s in stars).items()),
        "leaf_tag_multiplicities": sorted(Counter(leaves.values()).items()),
        "ranks": ranks,
        "active_sizes": active,
        "rank_32_characters": rank_32_characters,
        "image_exception_vertices": {f: exceptions[f-1] for f in rank_32_characters},
        "minimum_inverse_failures_per_leaf_tag": sorted(min_failure.items()),
        "required_inverse_failures": required,
        "image_exception_capacity": capacity,
    }


def check_parity_weight():
    monomials = [(i,) for i in range(4)] + list(combinations(range(4), 2))
    weights = Counter()
    for code in range(1 << len(monomials)):
        word = 0
        for index, monomial in enumerate(monomials):
            if code >> index & 1:
                word ^= sum(1 << f for f in range(16) if all(f >> i & 1 for i in monomial))
        weights[word.bit_count()] += 1
    assert weights[0] == 1 and min(weight for weight in weights if weight) == 4
    return sorted(weights.items())


if __name__ == "__main__":
    reports = [
        replay(next(ATTEMPTS.glob("attempt_0149*/work/matched_barrier.json")), tag_first=True),
        replay(next(ATTEMPTS.glob("attempt_0153*/work/matched.json"))),
    ]
    fresh = replay(WORK / "fresh_rank_only_counterexample.json", archived=False)
    weights = check_parity_weight()
    out = {"quadratic_weight_multiplicities": weights, "rank_only_counterexamples": reports,
           "fresh_rank_only_counterexample": fresh}
    (WORK / "counterexamples.json").write_text(json.dumps(out, indent=2) + "\n")
    for row in [*reports, fresh]:
        print(row["archive"], "failure requirement", row["required_inverse_failures"],
              "image capacity", row["image_exception_capacity"])
    print("Quadratic weights and multiplicities", weights)
