"""Joint integer/bit-vector model on four independently retagged physical blocks."""
from functools import reduce
from itertools import combinations

from z3 import And, BitVec, BitVecVal, If, Not, Or, Solver, Sum, sat

from probe_join import WORK, ext, inv, sig


def dot(f, t):
    return inv.dot(f, t)


def bit(value):
    return BitVecVal(value, 4)


def lookup(entries, index):
    value = bit(entries[-1])
    for i in range(len(entries) - 2, -1, -1):
        value = If(index == bit(i), bit(entries[i]), value)
    return value


def main():
    path = WORK.parent / "candidate/best_4x4.ir"
    source = [line.split()[1] for line in path.read_text().splitlines() if line.startswith("mul ")]
    target_rows = inv.classical()
    classified = []
    physical_edges = []
    for ((u, v),), args in zip(ext.physical_control(path), source, strict=True):
        a, b = sorted((u.bit_length() - 1, v.bit_length() - 1))
        _, x, y = map(int, args.split(","))
        assert a % 4 == (b - 16) // 4
        tag = sum(((target_rows[1 << k][a] >> b) & 1) << k for k in range(4))
        classified.append((a % 4, tag, sig(x, y)))
        physical_edges.append((a, b, tag))
    classes = sorted({c for _, _, c in classified})
    assert len(classified) == 64
    basis = [[BitVec(f"block_{block}_bit_{k}", 4) for k in range(4)] for block in range(4)]
    images = [[bit(0)] + [reduce(lambda x, y: x ^ y, [b[k] for k in range(4) if f >> k & 1])
                         for f in range(1, 16)] for b in basis]
    invertible = [v != bit(0) for row in images for v in row[1:]]
    active = {
        (block, f, tag): Or(*(images[block][f] == bit(g) for g in range(1, 16) if dot(g, tag)))
        for block in range(4) for f in range(1, 16) for tag in range(16)
    }
    triples = [(f, g, h) for f, g, h in combinations(range(1, 16), 3)
               if inv.INVERSE[f] ^ inv.INVERSE[g] == inv.INVERSE[h]]
    inverse = [[lookup(inv.INVERSE, v) for v in row] for row in images]
    inverse_cuts = [row[f] ^ row[g] == row[h] for row in inverse for f, g, h in triples]
    quotient_cuts = []
    for mask in range(1 << len(classes)):
        outside = [c for i, c in enumerate(classes) if mask >> i & 1]
        for f in range(1, 16):
            selected = [(b, t) for b, t, c in classified if c in outside]
            # The kept physical wedges are distinct coordinate pairs. A target
            # has a nonzero residue iff one of its selected pairs is outside.
            if any(dot(f, t) for _, t in selected):
                quotient_cuts.append(Or(*(active[b, f, t] for b, t in set(selected))))
    rank_floor = [Sum([If(active[b, f, t], 1, 0) for b, t, _ in classified]) >= 16
                  for f in range(1, 16)]

    def check(label, added, expect_inverse):
        solver = Solver()
        solver.set(timeout=15000)
        solver.add(*invertible, *rank_floor, *added)
        result = solver.check()
        if result == sat:
            m = solver.model()
            assert all(str(m.eval(h)) == "True" for h in solver.assertions())
            witness = [[m.eval(x).as_long() for x in row] for row in basis]
            re_tagged = [
                (u, v, sum(dot(witness[u % 4][k], t) << k for k in range(4)))
                for u, v, t in physical_edges
            ]
            replay = inv.check(label, inv.graph_matrices(re_tagged, 32))["summary"]
            assert replay["triples"] == 35
            assert (replay["violated"] == 0) == expect_inverse
        else:
            witness = None
        print(label, result, witness, flush=True)
        return result

    print(len(classes), "physical signatures", len(triples), "inverse triples",
          len(quotient_cuts), "tag-separation constraints", flush=True)
    assert check("joint", [*inverse_cuts, *quotient_cuts], True) == sat
    assert check("quotient passes, inverse fails", [*quotient_cuts, Not(And(*inverse_cuts))], False) == sat
    check("inverse passes, quotient fails", [*inverse_cuts, Not(And(*quotient_cuts))], True)


if __name__ == "__main__":
    main()
