"""Exact exterior flattening rank on unopened matrix multiplication inputs."""
from itertools import combinations
from math import comb
from pathlib import Path
import sys

ATTEMPTS = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0541_*/work"))))
from ir_replay import LINEAR, add, replay
from matmul.matmul import _parse


def set_bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def tensor(unopened):
    terms = []
    local = {u: i for i, u in enumerate(unopened)}
    for i in range(4):
        for j in range(4):
            for k in range(4):
                a, b = 4*i+k, 16+4*k+j
                for u, v in ((a, b), (b, a)):
                    if u in local:
                        terms.append((local[u], v, 4*i+j))
    return terms


def exterior_rank(terms, d, p, source):
    columns = {}
    for subset in combinations(range(d), p):
        mask = sum(1 << i for i in subset)
        for u, v, o in terms:
            domain, codomain = (v, o) if source == "V" else (o, v)
            if not (mask >> u & 1):
                column = (domain, mask)
                row = (codomain, mask | (1 << u))
                columns.setdefault(column, set()).symmetric_difference_update({row})
    rows = {r: i for i, r in enumerate(sorted(set().union(*columns.values())))}
    basis = {}
    for column in columns.values():
        add(basis, sum(1 << rows[r] for r in column))
    return len(basis)


def probe(path):
    cost, states, ops, _ = replay(path)
    inputs, _, outputs = _parse(path.read_text())
    original = dict(zip(inputs, range(32), strict=True))
    unopened = set(range(32))
    cuts = []
    for op, dst, src in ops:
        cuts.append(tuple(sorted(unopened)))
        for address in src:
            if address in original:
                unopened.discard(original[address])
        original.pop(dst, None)
    assert not unopened
    current = {address: 1 << o for o, address in enumerate(outputs)}
    products, pure = [], {}
    critical = None
    for k in reversed(range(len(ops))):
        op, dst, src = ops[k]
        args = [states[k][address] for address in src]
        tag = current.pop(dst, 0)
        if op == 'mul':
            if tag and all(args):
                assert max(args) <= LINEAR
                products.append((k, *args, tag))
        else:
            for address in src:
                current[address] = current.get(address, 0) ^ tag
        for value in args:
            if all(not (value >> (32 + i*32 + j) & 1)
                   for i in range(32) for j in range(i+1, 32)):
                add(pure, value & LINEAR)
        if critical is None and len(pure) == 32:
            critical = k
    seven = next((i for i, u in enumerate(cuts) if len(u) == 7), None)
    for label, cut in (('seven', seven), ('critical', critical)):
        if cut is None:
            print(cost, label, 'boundary absent')
            continue
        u = cuts[cut]
        d = len(u)
        mask = sum(1 << i for i in u)
        counts = [0, 0, 0]
        contraction = {}
        support_sizes = []
        for k, a, b, tag in products:
            restrictions = {a & mask, b & mask} - {0}
            if k < cut:
                assert not restrictions
            else:
                counts[len(restrictions)] += 1
                support = 0
                for i, coord in enumerate(u):
                    partner = (b if a >> coord & 1 else 0) ^ (a if b >> coord & 1 else 0)
                    support += bool(partner)
                    for v in set_bits(partner):
                        key = (i, v)
                        contraction[key] = contraction.get(key, 0) ^ tag
                if support:
                    support_sizes.append(support)
        if not d:
            print(cost, label, cut, "U=0, trivial floor")
            continue
        terms = tensor(u)
        expected = {}
        for i, v, o in terms:
            expected[i, v] = expected.get((i, v), 0) ^ (1 << o)
        assert {key: value for key, value in contraction.items() if value} == expected
        budget = 4 * d
        four_use = 0
        for size in sorted(support_sizes, reverse=True):
            if budget <= 0:
                break
            budget -= size
            four_use += 1
        assert budget <= 0
        print(cost, label, "pooled four-use floor", four_use)
        ordinary = exterior_rank(terms, d, 0, "V")
        groups = {i % 4 if i < 16 else 4 + (i-16)//4 for i in u}
        assert ordinary == 4 * len(groups)
        for source in ("V", "O"):
            vals = []
            for p in range(min(d, 7 if d == 7 else 2)):
                r = exterior_rank(terms, d, p, source)
                denom = comb(d-1, p)
                floor = max(0, (r + denom - 1)//denom - counts[2])
                assert floor <= counts[1]+counts[2]
                vals.append((p, r, denom, floor))
            print(cost, label, cut, 'U', d, 'touching', sum(counts[1:]),
                  'double', counts[2], 'ordinary', ordinary, 'source', source,
                  '(p, rank, divisor, floor)', vals, flush=True)



if __name__ == "__main__":
    for name in sys.argv[1:]:
        probe(Path(name))
