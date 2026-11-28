"""Label the tagged schedule directions by concrete, simultaneous GF(2) bases."""
import ast
from pathlib import Path
from random import Random

WORK = Path(__file__).resolve().parent


def rank(rows):
    basis = [0] * 32
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if not basis[i]:
                basis[i] = row
                break
            row ^= basis[i]
    return sum(bool(row) for row in basis)


def realize(operations, rng):
    born = {step[1] for step in operations if step[0] == "birth"}
    products = [step[1:] for step in operations if step[0] == "product"]
    vertices = {x[0] for u, v, _ in products for x in (u, v)}
    initial = sorted(vertices - born)
    active = [
        sorted({x[0] for u, v, tag in products if (f & tag).bit_count() % 2 for x in (u, v)})
        for f in range(1, 16)
    ]
    affected = {u: [i for i, seq in enumerate(active) if u in seq] for u in born}

    for _ in range(4):
        vectors = {u: 1 << i for i, u in enumerate(initial)}
        vectors.update({u: rng.getrandbits(32) for u in sorted(born)})
        scores = [rank(vectors[u] for u in seq) for seq in active]
        for _ in range(2500):
            bad = [i for i, score in enumerate(scores) if score < 32]
            if not bad:
                assert len(set(vectors.values())) == len(vectors)
                return vectors
            candidates = sorted(set(active[rng.choice(bad)]) & born)
            u = rng.choice(candidates)
            old = vectors[u]
            vectors[u] = rng.getrandbits(32)
            changes = {i: rank(vectors[v] for v in active[i]) for i in affected[u]}
            if sum(changes.values()) >= sum(scores[i] for i in changes):
                for i, score in changes.items():
                    scores[i] = score
            else:
                vectors[u] = old
    raise AssertionError("rank search exhausted")


def normalize_initial(operations, vectors):
    born = {step[1] for step in operations if step[0] == "birth"}
    original = sorted(vectors.keys() - born)
    slots = {}
    index = 0

    def reduce(value):
        out = 0
        while value and value.bit_length() in slots:
            pivot, bit = slots[value.bit_length()]
            value ^= pivot
            out ^= bit
        return value, out

    for value in [vectors[u] for u in original] + [1 << i for i in range(32)]:
        rest, partial = reduce(value)
        if rest:
            slots[rest.bit_length()] = rest, partial ^ (1 << index)
            index += 1
    assert index == 32
    result = {u: reduce(value)[1] for u, value in vectors.items()}
    assert all(result[u] == 1 << i for i, u in enumerate(original))
    return result


if __name__ == "__main__":
    rng = Random(114)
    by_products = {}
    for path in sorted(WORK.glob("tagged_witness_*.txt")):
        ops = [ast.literal_eval(line) for line in path.read_text().splitlines()]
        products = [step[1:] for step in ops if step[0] == "product"]
        if len(products) not in by_products:
            by_products[len(products)] = realize(ops, rng)
        vectors = normalize_initial(ops, by_products[len(products)])
        for f in range(1, 16):
            active = {x[0] for u, v, t in products if (f & t).bit_count() % 2 for x in (u, v)}
            assert rank(vectors[u] for u in active) == 32
        path.with_suffix(".basis").write_text("\n".join(f"{u} {v:08x}" for u, v in sorted(vectors.items())) + "\n")
        print(path.stem, len(vectors), "directions, all 15 ranks equal 32")
