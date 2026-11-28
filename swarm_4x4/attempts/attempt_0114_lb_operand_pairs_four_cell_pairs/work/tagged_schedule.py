"""Test if the Hall-tight character and occupancy constraints force a loss.

Each path's outer edges carry the same nonzero character tag. Its middle
edge carries a different nonzero tag. Every active subgraph then has a
perfect matching. The 15 character constraints enforce exactly 32 active
directions for each nonzero character.
"""
from collections import Counter
from pathlib import Path

from ortools.sat.python import cp_model

WORK = Path(__file__).resolve().parent


def tagged_graph(products):
    distinct = 120 - 2 * products
    paths = products - distinct // 2
    single_edges = products - 3 * paths
    model = cp_model.CpModel()
    # For each outer tag a choose at most one middle pair {b, a xor b}.
    path = {
        (a, b): model.new_bool_var(f"path_{a}_{b}")
        for a in range(1, 16)
        for b in range(1, 16)
        if b < a ^ b
    }
    singles = {a: model.new_int_var(0, single_edges, f"single_{a}") for a in range(1, 16)}
    model.add(sum(path.values()) == paths)
    model.add(sum(singles.values()) == single_edges)
    for a in range(1, 16):
        model.add(sum(v for (x, _), v in path.items() if x == a) <= 1)
        # Fourier coefficients of the active vertex count at nonzero tags.
        model.add(
            sum((3 * (a == x) + (a == y) + (a == x ^ y)) * v for (x, y), v in path.items())
            + 2 * singles[a] == 4
        )

    solver = cp_model.CpSolver()
    solver.parameters.random_seed = 114
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = 10
    status = solver.solve(model)
    assert status in (cp_model.FEASIBLE, cp_model.OPTIMAL), solver.status_name(status)

    edges, leaves, interiors = [], [], []
    vertex = 0
    for (a, b), v in path.items():
        if solver.value(v):
            edges.extend([(vertex, vertex+1, a), (vertex+1, vertex+2, b), (vertex+2, vertex+3, a)])
            if vertex:
                leaves.extend([vertex, vertex+3])
                interiors.extend([vertex+1, vertex+2])
            vertex += 4
    for a, v in singles.items():
        for _ in range(solver.value(v)):
            edges.append((vertex, vertex+1, a))
            leaves.extend([vertex, vertex+1])
            vertex += 2
    assert len(edges) == products and vertex == distinct

    # Independent direct check of the character counts and perfect matching.
    for f in range(1, 16):
        active = [(u, v) for u, v, a in edges if (f & a).bit_count() % 2]
        vertices = {u for e in active for u in e}
        assert len(vertices) == 32
        # Greedy from each path's endpoint is a perfect-matching test.
        unmatched = set(vertices)
        for u, v in active:
            if u in unmatched and v in unmatched:
                unmatched.remove(u)
                unmatched.remove(v)
        assert not unmatched
    return edges, leaves, interiors


def schedule(row, graph):
    c, n0, _, _, m4, _, _, products, _, _, r9, _, _, cancels = row
    assert c == 0
    m9 = r9 - 31
    births = n0 - 16 + cancels
    distinct = 120 - 2 * products
    repeat9 = 9 + m9 + births - distinct
    repeat4 = m4 - m9 - 5
    assert repeat4 in (0, 1) and repeat9 in (0, 1)
    edges, leaves, interiors = graph
    high = set(leaves[:m9 - 2 * repeat9]) | set(interiors[:repeat9])
    mid = set(u for u in leaves if u not in high)
    mid = set(sorted(mid)[:5 - repeat4]) | set(interiors[repeat9:repeat9 + repeat4])

    uses = Counter(u for i, j, _ in edges for u in (i, j))
    assert sum(uses[u] for u in high) == m9
    assert sum(uses[u] for u in high | mid) == m4
    assert len(set(uses) - high - mid - set(range(4))) == births

    cheap = {u: u + 1 for u in range(4)}
    slower = {u: a for a, u in enumerate(sorted(mid), 5)}
    slower.update({u: a for a, u in enumerate(sorted(high), 10)})
    instructions = []
    for i, j, tag in edges:
        for u in (i, j):
            if u not in slower and u not in cheap:
                slot = min(set(range(1, 5)) - set(cheap.values()))
                cheap[u] = slot
                instructions.append(("birth", u, slot))
        state = cheap | slower
        instructions.append(("product", (i, state[i]), (j, state[j]), tag))
        for u in (i, j):
            uses[u] -= 1
            if uses[u] == 0:
                cheap.pop(u, None)

    # Reconstruct resident sets from the physical writes and verify zero charges.
    for threshold in (4, 9):
        mem = {u + 1: u for u in range(threshold)}
        if threshold == 9:
            mem = {u + 1: u for u in range(4)} | {a: u for u, a in slower.items() if a <= 9}
        seen = set(mem.values())
        for op in instructions:
            if op[0] == "birth":
                _, u, a = op
                assert u not in seen
                mem[a] = u
                seen.add(u)
            else:
                _, left, right, _ = op
                for u, a in (left, right):
                    if u in seen:
                        assert u in mem.values()
                    if a <= threshold:
                        assert mem[a] == u
    return instructions


def main():
    rows = [tuple(map(int, line.split())) for line in (WORK / "rows443.txt").read_text().splitlines()]
    graphs = {products: tagged_graph(products) for products in (35, 36)}
    counts = Counter()
    eliminated = []
    for i, row in enumerate(rows, 1):
        c, n0, _, _, _, _, _, p, _, _, r9, _, _, d = row
        # CleanBasis gives 3*k <= 4*B9+8*P-544 for its untouched-by-ADD/SUB count k.
        # At this cap the right-hand side is <3, so A >= 32. The same Hall
        # cover must also satisfy 480+5*c <= 4*len(cover)+8*P.
        b9 = 9 + r9 + c - 31 + n0 + d
        assert 0 <= 4*b9 + 8*p - 544 < 5
        k_max = (4*b9 + 8*p - 544) // 3
        cover_max = (2*b9 - 32 + k_max) // 2
        if 480 + 5*c > 4*cover_max + 8*p:
            eliminated.append((i, c, p, cover_max))
            continue
        instructions = schedule(row, graphs[p])
        counts[p] += 1
        (WORK / f"tagged_witness_{i:02}.txt").write_text("\n".join(map(str, instructions)) + "\n")
    print("Excluded by sharing one Hall-9 cover with both incidence bounds:", eliminated)
    print("Joint tagged zero-reentry witnesses by product count:", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
