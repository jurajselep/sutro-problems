"""Follow read-before-write versions from final outputs and test displacement."""
import json
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from matmul import matmul as mm


def span(words):
    basis = {}
    for word in words:
        while word:
            bit = word.bit_length() - 1
            if bit not in basis:
                basis[bit] = word
                break
            word ^= basis[bit]
    return basis


def outside(word, basis):
    for bit in sorted(basis, reverse=True):
        if word >> bit & 1:
            word ^= basis[bit]
    return bool(word)


def scan(path):
    ir = Path(path).read_text()
    score = mm.score_4x4(ir)
    inputs, ops, outputs = mm._parse(ir)
    mem = dict(zip(inputs, range(len(inputs))))
    # Each copy preserves its origin; every arithmetic operation gets a new one.
    origin = list(range(len(inputs)))
    poly = [{(i,): 1} for i in range(len(inputs))]
    reads = defaultdict(list)
    by_version = defaultdict(list)
    steps = []
    for t, (kind, operands) in enumerate(ops, 1):
        dest, *src = operands
        if kind != 'copy' and len(src) == 1:
            src.insert(0, dest)
        vs = [mem[a] for a in src]
        new = len(origin)
        origin.append(origin[vs[0]] if kind == 'copy' else new)
        val = poly[vs[0]] if kind == 'copy' else mm._POLYNOMIAL_BINARY[kind](*(poly[v] for v in vs))
        poly.append(val)
        steps.append((t, dest, mem.get(dest), dict(mem), list(zip(src, vs))))
        mem[dest] = new
    def record(t, a, v):
        reads[origin[v]].append((t, a, v))
        by_version[v].append((t, a))
    for a in outputs:
        record(len(ops) + 1, a, mem[a])
    for (t, _, _, _, src), v in reversed(list(zip(steps, range(len(inputs), len(origin))))):
        if by_version[v]:
            for a, s in src:
                record(t, a, s)

    direction = [sum(1 << mon[0] for mon, c in p.items() if len(mon) == 1 and c % 2)
                 for p in poly]
    is_pure = [all(len(mon) != 2 or not c % 2 or mon[0] == mon[1]
                   for mon, c in p.items()) for p in poly]
    basis = {}
    pivot = None
    for t, _, _, before, src in reversed(steps):
        basis = span([*basis.values(), *(direction[v] for _, v in src if is_pure[v])])
        if len(basis) == len(inputs):
            pivot = t
            at_pivot = before
            break
    assert pivot is not None

    result = {}
    for cap in (1, 4, 9, 16, 25):
        exact_events, separation_events = [], []
        first_recompute = None
        for t, dest, old, before, src in steps:
            if dest > cap or old is None or not by_version[old]:
                continue
            ident = origin[old]
            new = len(inputs) + t - 1
            after = before | {dest: new}
            future = sorted(r for r in reads[ident] if r[0] > t)
            if (future and origin[new] != ident and
                    not any(a <= cap and origin[v] == ident for a, v in after.items())):
                high_before = [a for a, v in after.items() if a > cap and origin[v] == ident]
                assert future[0][1] > cap and future[0][1] in high_before
                assert after[future[0][1]] == future[0][2]
                exact_events.append(dict(step=t, dest=dest, origin=ident, reads=future,
                                         high_after=high_before))
            if first_recompute is None and all(poly[v] != poly[old] for v in after.values()):
                later = min(((s, a, v) for v, p in enumerate(poly) if p == poly[old]
                             for s, a in by_version[v] if s > t), default=None)
                if later:
                    hs = [(s, a) for s, _, _, _, operands in steps[t:later[0]]
                          for a, _ in operands if a > cap]
                    first_recompute = dict(step=t, read=later, high_through_read=hs)
            if t >= pivot:
                continue
            cheap_live = span(direction[v] for a, v in after.items()
                              if a <= cap and any(s > t for s, _ in by_version[v]))
            if not outside(direction[old], cheap_live):
                continue
            recovered = [(a, v) for a, v in at_pivot.items() if a <= cap
                         and outside(direction[v], cheap_live)
                         and any(s >= pivot for s, _ in by_version[v])]
            if recovered:
                high = [(s, a, v) for s, _, _, _, operands in steps[t:pivot - 1]
                        for a, v in operands if a > cap]
                assert high
                separation_events.append(dict(step=t, dest=dest, recovery=recovered,
                                              high_before_pivot=high))
        result[cap] = dict(exact_events=len(exact_events), first_exact=next(iter(exact_events), None),
                           first_recompute=first_recompute, separation_events=len(separation_events),
                           first_separation=next(iter(separation_events), None))
    return dict(score=score, pivot=pivot, caps=result)


for path in sys.argv[1:]:
    print(json.dumps(dict(path=path, **scan(path))))
