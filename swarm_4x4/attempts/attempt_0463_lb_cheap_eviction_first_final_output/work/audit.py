"""Independent full 96-column rank replay and canonical control checks."""
from pathlib import Path
import json
import random
from itertools import combinations

import matmul

from koszul import HERE, SOURCE, bound


def target_slices():
    return [tuple((1 << (16 + 4*k + j) if r == 4*i + k
                   else 1 << (4*i + k) if r == 16 + 4*k + j else 0)
                  for r in range(32) for k in [r % 4 if r < 16 else (r - 16) // 4])
            for i in range(4) for j in range(4)]


def xor_selected(target, mask):
    accum = [0] * 32
    for i, form in enumerate(target):
        if (mask >> i) & 1:
            accum = [a ^ b for a, b in zip(accum, form)]
    return accum


def reduce_rank(rows, columns):
    rows = rows[:]
    count = 0
    for column in range(columns):
        pivot = next((k for k in range(count, len(rows)) if (rows[k] >> column) & 1), None)
        if pivot is None:
            continue
        rows[count], rows[pivot] = rows[pivot], rows[count]
        for k in range(count + 1, len(rows)):
            if (rows[k] >> column) & 1:
                rows[k] ^= rows[count]
        count += 1
    return count


def terms(line):
    op, addresses = line.split()
    dst, *src = tuple(map(int, addresses.split(",")))
    if len(src) == 1 and op != "copy":
        src.insert(0, dst)
    return op, dst, src


def replay_tags(lines):
    original = [int(a) for a in lines[0].split(",")]
    final = [int(a) for a in lines[-1].split(",")]
    cells = dict.fromkeys(original, 0)
    products = 0
    for line in lines[1:-1]:
        op, dst, src = terms(line)
        if op == "mul":
            cells[dst] = 1 << products
            products += 1
        else:
            values = [cells[a] for a in src]
            cells[dst] = values[0] ^ (values[1] if len(values) == 2 else 0)
    return [sum(((cells[a] >> gate) & 1) << j for j, a in enumerate(final))
            for gate in range(products)]


def main():
    target = target_slices()
    units = [1 << b for b in range(16)]
    triples = list(combinations(units, 3)) + [(18, 260, 576), (51007, 24955, 13837)]
    rng = random.Random(463)
    triples += [tuple(rng.sample(range(1, 1 << 16), 3)) for _ in range(300)]
    for triple in triples:
        a, b, c = [xor_selected(target, m) for m in triple]
        matrix = [((c[r] << 32) | (b[r] << 64)) for r in range(32)]
        matrix += [(c[r] | (a[r] << 64)) for r in range(32)]
        matrix += [(b[r] | (a[r] << 32)) for r in range(32)]
        assert reduce_rank(matrix, 96) == 4 * bound(triple)[0]
    controls = json.loads(SOURCE.read_text())["controls"]
    paths = [HERE.parent / "candidate/best_4x4.ir",
             *HERE.parent.parent.glob("attempt_0112_*/work/best_r25.ir"),
             *HERE.parent.parent.glob("attempt_0378_*/work/cheap_chain_quadratic.ir")]
    for path, record in zip(paths, controls, strict=True):
        ir = path.read_text()
        assert matmul.score_4x4(ir) == record["cost"]
        assert replay_tags(ir.splitlines()) == record["tags"]
    print(f"Verified {len(triples)} full ranks and all three canonical control scores and tag lists")


if __name__ == "__main__":
    main()
