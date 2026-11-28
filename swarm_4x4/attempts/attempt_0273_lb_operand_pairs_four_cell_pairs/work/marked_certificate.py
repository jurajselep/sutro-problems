"""Construct and verify short contraction duals for the anchor 176 obstruction."""
from itertools import combinations
from exterior_probe import ANCHORS, insert, json, stage_events

MARKED = (0, 2, 9, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31)


def contraction(pair, i):
    a, b = pair
    return (b if a >> i & 1 else 0) ^ (a if b >> i & 1 else 0)


def basis_duals(pairs, i):
    basis = {}
    for pair in pairs:
        insert(basis, contraction(pair, i))
    residues = []
    for k in range(32):
        vector = 1 << k
        for pivot, row in sorted(basis.items(), reverse=True):
            if vector >> pivot & 1:
                vector ^= row
        residues.append(vector)

    def witness(j):
        if not residues[j]:
            return 0
        bit = residues[j] & -residues[j]
        return sum(1 << k for k, residue in enumerate(residues) if residue & bit)
    return witness


def verify(pairs, certificate):
    marked = certificate["marked"]
    assert len(set(marked)) == len(marked) and 16 < len(marked)
    neighbors = {i: set() for i in marked}
    blocked = {}
    for i, j, mask in certificate["blocked"]:
        mask = int(mask, 16)
        assert i != j and i in neighbors and j in neighbors and mask >> j & 1
        assert all((contraction(pair, i) & mask).bit_count() % 2 == 0 for pair in pairs)
        blocked[frozenset((i, j))] = mask
    for i, j in combinations(marked, 2):
        if frozenset((i, j)) not in blocked:
            neighbors[i].add(j)
            neighbors[j].add(i)
    degree = max(map(len, neighbors.values()))
    common = max(len(neighbors[i] & neighbors[j]) for i, j in combinations(marked, 2))
    assert degree <= 3 and common <= 2
    return degree, common


if __name__ == "__main__":
    data = json.loads((ANCHORS / "anchor-176.json").read_text())
    options = sorted(set().union(*map(set, stage_events(data, "retimed"))))
    dual = {i: basis_duals(options, i) for i in MARKED}
    certificate = {"marked": MARKED, "blocked": []}
    for i, j in combinations(MARKED, 2):
        first = dual[i](j)
        second = dual[j](i)
        if first:
            certificate["blocked"].append((i, j, hex(first)))
        elif second:
            certificate["blocked"].append((j, i, hex(second)))
    certificate["degree"], certificate["common"] = verify(options, certificate)
    print(json.dumps(certificate, indent=2))
