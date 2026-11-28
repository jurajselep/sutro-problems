"""All-label test using one-input contractions of the full exterior quotient."""
from functools import lru_cache
from itertools import combinations
from exterior_probe import ANCHORS, COORDS, insert, json, stage_events, support, wedge

REVERSE = {index: pair for pair, index in COORDS.items()}


def partners(events):
    rows = [{} for _ in range(32)]
    for a, b in set().union(*(set(options) for options in events)):
        fibers = [0] * 32
        for coord in support(wedge(a, b)):
            x, y = REVERSE[coord]
            if x < 32:
                fibers[x] ^= 1 << y
            if y < 32:
                fibers[y] ^= 1 << x
        for basis, fiber in zip(rows, fibers, strict=True):
            insert(basis, fiber)

    def in_span(basis, vector):
        while vector:
            row = basis.get(vector.bit_length() - 1)
            if row is None:
                return False
            vector ^= row
        return True

    return [sum(1 << j for j in range(32) if i != j
                and in_span(rows[i], 1 << j) and in_span(rows[j], 1 << i))
            for i in range(32)]


def exact_cover(neighbors):
    if min(n.bit_count() for n in neighbors) < 4:
        return None, 0, 0
    full = (1 << 32) - 1
    if all(bits == (full ^ (1 << i)) for i, bits in enumerate(neighbors)):
        return list(range(32)), 0, 0
    branches = 0

    @lru_cache(maxsize=None)
    def search(remaining):
        nonlocal branches
        if not remaining:
            return ()
        pivot = min(support(remaining), key=lambda i: (neighbors[i] & remaining).bit_count())
        possible_right = neighbors[pivot] & remaining
        if possible_right.bit_count() < 4:
            return None
        seen = set()
        for side in combinations(support(possible_right), 4):
            left_space = remaining
            for x in side:
                left_space &= neighbors[x]
            if left_space.bit_count() < 4:
                continue
            right_mask = sum(1 << x for x in side)
            for triple in combinations(support(left_space ^ (1 << pivot)), 3):
                block = right_mask | (1 << pivot) | sum(1 << x for x in triple)
                if block in seen:
                    continue
                seen.add(block)
                branches += 1
                rest = search(remaining ^ block)
                if rest is not None:
                    return ((pivot, *triple), side), *rest
        return None

    found = search(full)
    if found is None:
        return None, branches, search.cache_info().currsize
    labels = [block[0][i] for i in range(4) for block in found]
    labels += [v for block in found for v in block[1]]
    return labels, branches, search.cache_info().currsize


if __name__ == "__main__":
    for path in sorted(ANCHORS.glob("anchor-*.json")):
        events = stage_events(json.loads(path.read_text()), "retimed")
        adj = partners(events)
        labels, branches, states = exact_cover(adj)
        if labels is not None:
            assert len(set(labels)) == 32
            for x in range(4):
                for i in range(4):
                    for j in range(4):
                        assert adj[labels[4*i+x]] >> labels[16+4*x+j] & 1
        print(path.stem, "degrees", [bits.bit_count() for bits in adj],
              "branches", branches, "states", states, "labels", labels, flush=True)
