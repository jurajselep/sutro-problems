"""Replay the alternating rank-completion quota on exact scored IR."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(next(Path("../").glob("attempt_0098_*/work")).resolve()))
from dependency_paths import bits, build, rank_mod


def rank(rows):
    return rank_mod([], rows)


def alternating_rows(polynomial):
    rows = [0] * 32
    for bit in bits(polynomial):
        i, j = divmod(bit, 32)
        rows[i] ^= 1 << j
        rows[j] ^= 1 << i
    return rows


def characters():
    for permutation in permutations(range(4)):
        yield sum(1 << (4*i + j) for i, j in enumerate(permutation))
    for i in range(4):
        for j in range(4):
            if i != j:
                yield 0x8421 ^ (1 << (4*i + j))


def probe(path):
    score, states, args, kinds, _, products, outputs = build(path)
    coefficients = {v: 0 for v in args}
    for i, v in enumerate(outputs):
        coefficients[v] ^= 1 << i
    for v in reversed(args):
        if kinds[v] != "mul":
            for parent, _ in args[v]:
                if parent > 0:
                    coefficients[parent] ^= coefficients[v]

    chars = {}
    for tag in characters():
        target = 0
        for i in bits(tag):
            target ^= products[outputs[i]]
        active = [v for v in args if kinds[v] == "mul"
                  and (tag & coefficients[v]).bit_count() % 2 and products[v]]
        assert rank(alternating_rows(target)) == 32
        active = [(v, products[v], sum(1 << i for i in
                  {i for edge in bits(products[v]) for i in divmod(edge, 32)})) for v in active]
        chars[tag] = alternating_rows(target), active

    unopened = (1 << 32) - 1
    high_reads = sum(a > 25 for sources in args.values() for _, a in sources)
    high_reads += sum(a > 25 and v in outputs for a, v in states[-1].items())
    counts = Counter()
    best = None
    for cut in range(len(states)):
        if cut:
            for v, _ in args[cut]:
                if v < 0 and unopened & (1 << (-v - 1)):
                    unopened ^= 1 << (-v - 1)
        if not 1 <= unopened.bit_count() <= 7:
            continue
        counts["cuts"] += 1
        for tag, (target, active) in chars.items():
            prescribed = [target[i] for i in bits(unopened)]
            r, s = rank(prescribed), rank(row & unopened for row in prescribed)
            assert s % 2 == 0
            quota = r - s // 2
            baseline = max(4, (r + 1) // 2)
            residual = 0
            touching = 0
            for v, product, support in active:
                if v > cut and unopened & support:
                    residual ^= product
                    touching += 1
            rows = alternating_rows(residual)
            assert [rows[i] for i in bits(unopened)] == prescribed
            assert 2 * touching >= rank(rows) >= 2 * quota
            counts["character_cuts"] += 1
            counts["strict_vs_row_rank"] += quota > (r + 1) // 2
            counts["strict"] += quota > baseline
            counts["tight"] += quota == touching
            row = (quota - baseline, cut, hex(tag), list(bits(unopened)), r, s, quota, touching)
            if best is None or row[0] > best[0]:
                best = row
    print(f"{path.name}: score={score} R25={high_reads} {dict(counts)}", flush=True)
    print("  (gain, cut, tag, unopened, r, s, quota, active touching) =", best, flush=True)
    return counts


if __name__ == "__main__":
    for name in sys.argv[1:]:
        probe(Path(name))
