"""Join classical schedules at matching live polynomials and reprice both address layouts."""
import argparse
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import chain, product
import json
from math import isqrt
from pathlib import Path
import sys

import numpy as np

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
sys.path.insert(0, str(ATTEMPTS.parents[1]))
from matmul import _parse, score_4x4

WIDTH = 64
CELLS = range(1, WIDTH + 1)
TIERS = np.array([1 + isqrt(i) for i in range(WIDTH)], dtype=np.int32)


def relabelings():
    tables = []
    for r, c, k, transpose in product(range(4), range(4), range(4), (False, True)):
        tags = np.zeros(288, dtype=np.uint16)
        for i, j in product(range(4), repeat=2):
            row, col = (i+r)%4, (j+c)%4
            ii, jj = (i+k)%4, (j+k)%4
            tags[1+4*i+j] = (17+4*jj+row) if transpose else (1+4*row+jj)
            tags[17+4*i+j] = (1+4*col+ii) if transpose else (17+4*ii+col)
            for mask in range(1,16):
                rotated = ((mask << k) | (mask >> (4-k))) & 15
                cell = 4*col+row if transpose else 4*row+col
                tags[32+16*(4*i+j)+mask] = 32+16*cell+rotated
        tables.append(tags)
    return np.array(tables)


TRANSFORMS = relabelings()


@lru_cache(maxsize=None)
def canonical(signature):
    images = TRANSFORMS[:, signature]
    sorted_images = np.sort(images, axis=1)
    keep = np.arange(len(images))
    for col in sorted_images.T:
        v = col[keep]
        keep = keep[v == v.min()]
        if len(keep) == 1:
            break
    symmetry = int(keep[0])
    order = np.argsort(images[symmetry], kind="stable").tolist()
    return tuple(sorted_images[symmetry].tolist()), order, symmetry


def value(op, sources):
    if op == "copy":
        return sources[0]
    a, b = sorted(sources)
    if op == "mul" and 1 <= a <= 16 < b <= 32:
        row, k = divmod(a - 1, 4)
        k2, col = divmod(b - 17, 4)
        if k == k2:
            return 32 + 16 * (4 * row + col) + (1 << k)
    if op == "add" and a > 32 and (a - 32) // 16 == (b - 32) // 16 and (a & b & 15) == 0:
        return a | b
    raise ValueError("outside the classical contraction model")


def trace(path):
    inputs, ops, outputs = _parse(path.read_text())
    instructions = []
    for op, args in ops:
        sources = args if len(args) == 2 and op != "copy" else args[1:]
        instructions.append((op, args[0], tuple(sources)))
    if max(chain(inputs, outputs, *(args for _, args in ops))) > WIDTH:
        raise ValueError("outside the address model")
    return inputs, instructions, outputs


def cuts(program, stride, symmetries=False):
    inputs, ops, outputs = program
    live = set(outputs)
    need = [None] * len(ops)
    suffix = Counter(outputs)
    for k in reversed(range(len(ops))):
        _, dest, sources = ops[k]
        live.discard(dest)
        live.update(sources)
        need[k] = live.copy()
        suffix.update(sources)
    mem = {address: i for i, address in enumerate(inputs, 1)}
    prefix = Counter()
    products = 0
    for k, (op, dest, sources) in enumerate(ops):
        if k > 0 and products % stride == 0:
            required = need[k]
            # Equal-polynomial obligations must be paired bijectively. Within each
            # class, pair the busiest addresses on either side. Do the same for
            # unbound addresses. Sorting total loads afterwards minimizes read cost.
            free = set(CELLS) - required
            def ordered(weights):
                fixed = sorted(required, key=lambda a: (mem[a], -weights[a], a))
                return fixed + sorted(free, key=lambda a: (-weights[a], a))
            left = ordered(prefix)
            right = ordered(suffix)
            signature = tuple(mem[a] for a in left[:len(required)])
            symmetry = 0
            if symmetries:
                signature, order, symmetry = canonical(signature)
                left = [left[n] for n in order] + left[len(order):]
                right = [right[n] for n in order] + right[len(order):]
            yield k, signature, left, right, bytes(prefix[a] for a in left), bytes(suffix[a] for a in right), symmetry
        mem[dest] = value(op, [mem[a] for a in sources])
        products += op == "mul"
        prefix.update(sources)
        suffix.subtract(sources)


def materialize(paths, first, second, symmetries=False):
    left, right = (trace(ATTEMPTS / paths[index]) for index, _ in (first, second))
    lhs, rhs = [next(c for c in cuts(prog, 1, symmetries) if c[0] == k) for prog, (_, k) in zip((left, right), (first, second))]
    assert lhs[1] == rhs[1]
    pairs = sorted(range(WIDTH), key=lambda i: -(lhs[4][i] + rhs[5][i]))
    maps = [{item[cell]: i for i, cell in enumerate(pairs, 1)} for item in (lhs[2], rhs[3])]
    def addresses(items, mapping):
        return ",".join(str(mapping[a]) for a in items)
    prefix_map, suffix_map = TRANSFORMS[lhs[6]], TRANSFORMS[rhs[6]]
    inputs = sorted(zip(prefix_map[1:33], left[0]))
    outputs = sorted((suffix_map[32+16*i+15], a) for i, a in enumerate(right[2]))
    rows = [addresses([a for _, a in inputs], maps[0])]
    for block, mapping in zip((left[1][:first[1]], right[1][second[1]:]), maps):
        for op, dest, sources in block:
            rows.append(op + " " + addresses([dest, *sources], mapping))
    rows.append(addresses([a for _, a in outputs], maps[1]))
    return "\n".join(rows) + "\n"


def search(limit, cap, stride, symmetries):
    index = json.loads((WORK / "census.json").read_text())
    families = defaultdict(deque)
    for score, path in index:
        if score <= cap:
            families[path.split("/")[0]].append(path)
    paths = []
    while families and len(paths) < limit:
        for family in list(families):
            paths.append(families[family].popleft())
            if not families[family]:
                del families[family]
            if len(paths) == limit:
                break
    controls = WORK.parent / "candidate/best_4x4.ir"
    best = score_4x4(controls.read_text())
    groups = defaultdict(lambda: ({}, {}))
    tested = skipped = 0
    for index, path in enumerate(paths):
        try:
            states = list(cuts(trace(ATTEMPTS / path), stride, symmetries))
        except (ValueError, KeyError):
            skipped += 1
            continue
        for k, key, _, _, prefix, suffix, _ in states:
            a, b = groups[key]
            a.setdefault(prefix, (index, k))
            b.setdefault(suffix, (index, k))
            tested += 1
        if (index + 1) % 1000 == 0:
            print("indexed", index + 1, "states", tested, flush=True)
    print("indexed", len(paths), "skipped", skipped, "states", tested, "matching groups", len(groups), flush=True)
    # Scores are sums of bytes promoted before addition. Iterate in bounded
    # tiles so the largest group cannot materialize a quadratic workspace.
    comparisons = 0
    for a, b in groups.values():
        if len(a) == len(b) == 1 and next(iter(a.values())) == next(iter(b.values())):
            continue
        lkeys, rkeys = list(a), list(b)
        la = np.frombuffer(b"".join(lkeys), dtype=np.uint8).reshape(-1, WIDTH).astype(np.int16)
        rb = np.frombuffer(b"".join(rkeys), dtype=np.uint8).reshape(-1, WIDTH).astype(np.int16)
        for i in range(0, len(la), 16):
            for j in range(0, len(rb), 256):
                sums = la[i:i+16, None, :] + rb[None, j:j+256, :]
                sums.sort(axis=2)
                cost = sums @ TIERS[::-1]
                comparisons += cost.size
                lowest = int(cost.min())
                if lowest < best:
                    x, y = np.unravel_index(cost.argmin(), cost.shape)
                    first, second = a[lkeys[i+x]], b[rkeys[j+y]]
                    ir = materialize(paths, first, second, symmetries)
                    exact = score_4x4(ir)
                    assert exact == lowest, (exact, lowest)
                    evidence = [(paths[n], k) for n, k in (first, second)]
                    controls.write_text(ir)
                    (WORK / "winner.json").write_text(json.dumps(dict(score=exact, sources=evidence, symmetries=symmetries)))
                    best = exact
                    print("improvement", best, evidence, flush=True)
    print("checked", comparisons, "distinct prefix/suffix profile pairs, best", best, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, required=True)
    parser.add_argument("--cap", type=int, required=True)
    parser.add_argument("--stride", type=int, required=True)
    parser.add_argument("--symmetries", action="store_true")
    args = parser.parse_args()
    search(args.limit, args.cap, args.stride, args.symmetries)
