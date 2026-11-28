"""Build simultaneous four- and nine-cell no-loss witnesses for the count rows.

The directions and products are abstract, so this probe tests only cardinality,
an initial placement, read tiers, one-slot births and capacity at both cuts.
"""
from collections import Counter
from pathlib import Path

WORK = Path(__file__).resolve().parent


def witness(row):
    c, n0, _, _, m4, _, _, products, _, _, r9, _, _, cancels = row
    m9 = r9 + c - 31
    births = n0 - 16 + cancels
    # Use all arrival tokens except for deliberate repeated reads of slow-only
    # directions. A repeated read of such an operand is no last-copy loss.
    distinct = 120 - 2 * products
    repeat9 = 9 + m9 + births - distinct
    repeat4 = m4 - m9 - 5
    assert repeat4 in (0, 1) and repeat9 in (0, 1)

    edges, leaves, middle = [], [], []
    next_vertex = 4

    if c == 4:
        # Four initial cheap centers, with their first four leaves all high.
        for u in range(4):
            for _ in range(4):
                edges.append((u, next_vertex))
                leaves.append(next_vertex)
                next_vertex += 1
    else:
        edges.extend([(0, 1), (1, 2), (2, 3)])
        if c == 1:
            for u in (1, 1):
                edges.append((u, next_vertex))
                leaves.append(next_vertex)
                next_vertex += 1

    vertices_left = distinct - next_vertex
    products_left = products - len(edges)
    components = vertices_left - products_left
    assert 0 < components <= products_left
    for length in [products_left - components + 1] + [1] * (components - 1):
        edges.extend((next_vertex + i, next_vertex + i + 1) for i in range(length))
        leaves.extend([next_vertex, next_vertex + length])
        middle.extend(range(next_vertex + 1, next_vertex + length))
        next_vertex += length + 1

    high = set(leaves[:m9 - 2 * repeat9])
    for _ in range(repeat9):
        high.add(middle.pop())
    leaves = [u for u in leaves if u not in high]
    mid = set(leaves[:5 - repeat4])
    for _ in range(repeat4):
        mid.add(middle.pop())

    uses = Counter(u for e in edges for u in e)
    assert sum(uses[u] for u in high) == m9
    assert sum(uses[u] for u in high | mid) == m4
    assert len(edges) == products and len(uses) == distinct
    assert sum(n >= 4 for n in uses.values()) >= c
    assert len(uses.keys() - high - mid - set(range(4))) == births

    # Carry all resident copies until their final requirement. Every write is
    # to one currently free slot. Middle-tier inputs stay in their own slots.
    fast = {u: u + 1 for u in range(4)}
    middle_cells = {u: slot for slot, u in enumerate(sorted(mid), 5)}
    high_cells = {u: slot for slot, u in enumerate(sorted(high), 10)}
    operations = []
    for edge in edges:
        for u in edge:
            if u not in high and u not in middle_cells and u not in fast:
                slot = min(set(range(1, 5)) - set(fast.values()))
                fast[u] = slot
                operations.append(("birth", u, slot))
        address = fast | middle_cells | high_cells
        operations.append(("use", [(u, address[u]) for u in edge]))
        for u in edge:
            uses[u] -= 1
            if uses[u] == 0:
                fast.pop(u, None)
                middle_cells.pop(u, None)
    return operations


if __name__ == "__main__":
    rows = [tuple(map(int, line.split())) for line in (WORK / "rows443.txt").read_text().splitlines()]
    results = Counter()
    for i, row in enumerate(rows, 1):
        try:
            operations = witness(row)
        except (ValueError, AssertionError):
            print(f"row {i}: construction failed")
            raise
        results[row[7]] += 1
        if i == 1:
            (WORK / "projected_example.txt").write_text("\n".join(map(str, operations)) + "\n")
    print(f"Joint no-loss schedules by exact-product count: {dict(sorted(results.items()))}")
