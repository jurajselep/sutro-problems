"""Check pooled Hall matching on the frozen 665-point physical program."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random

from component_hall import match

HERE = Path(__file__).resolve().parents[1]
COORDS = tuple(combinations(range(32), 2))


def wedge(u, v):
    return sum((((u >> i & 1) & (v >> j & 1)) ^ ((u >> j & 1) & (v >> i & 1))) << k
               for k, (i, j) in enumerate(COORDS))


def control():
    lines = (HERE / "candidate/best_4x4.ir").read_text().splitlines()
    inputs = list(map(int, lines[0].split(",")))
    outputs = set(map(int, lines[-1].split(",")))
    mem = {a: (1 << i, 0) for i, a in enumerate(inputs)}
    steps = []
    for line in lines[1:-1]:
        op, args = line.split()
        dst, *src = map(int, args.split(","))
        vals = [mem[a] for a in src]
        if op == "mul":
            assert not any(q for _, q in vals)
            out = (0, wedge(vals[0][0], vals[1][0]))
        elif op == "copy":
            out = vals[0]
        else:
            out = (vals[0][0] ^ vals[1][0], vals[0][1] ^ vals[1][1])
            assert out[0] == 0  # This classical control only adds products.
        steps.append((op, dst, src, vals, out))
        mem[dst] = out

    demanded = outputs.copy()
    slots = []
    for op, dst, src, vals, out in reversed(steps):
        if dst not in demanded:
            continue
        demanded.remove(dst)
        if not out[1]:
            continue
        if op == "mul":
            slots.extend(u for u, _ in vals)
        else:
            demanded.update(a for a, (_, q) in zip(src, vals) if q)
    degree = Counter(slots)
    assert len(degree) == 32 and set(degree.values()) == {4}
    edges = {(i, copy): [j for j, u in enumerate(slots) if u >> i & 1]
             for i in range(32) for copy in range(4)}
    assert match(edges) == 0
    print("Frozen control:", len(edges), "demands,", len(slots), "physical slots, deficit 0")


def rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in basis:
                basis[i] = v
                break
            v ^= basis[i]
    return len(basis)


def contraction_formula():
    rng = Random(298)
    vectors = [1 << i for i in range(32)]
    vectors += [(1 << i) | (1 << j) for i, j in COORDS]
    vectors += [rng.getrandbits(32) for _ in range(1000)]
    for w in vectors:
        output_contractions = []
        for i in range(4):
            for j in range(4):
                v = 0
                for k in range(4):
                    a, b = 4 * i + k, 16 + 4 * k + j
                    v |= ((w >> a & 1) << b) | ((w >> b & 1) << a)
                output_contractions.append(v)
        a, b = (rank((w >> (offset + 4 * i)) & 15 for i in range(4)) for offset in (0, 16))
        assert rank(output_contractions) == 16 - (4 - a) * (4 - b)
    print("Contraction rank formula:", len(vectors), "independent rank computations")


if __name__ == "__main__":
    control()
    contraction_formula()
