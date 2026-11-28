"""Replay exact-product timing and verify the potential on the frozen IR."""
from collections import defaultdict
from math import isqrt
from pathlib import Path

from reentry import TIERS, charges
from retime import COORD, wedge


def run(path):
    lines = path.read_text().splitlines()
    inputs = list(map(int, lines[0].split(",")))
    outputs = list(map(int, lines[-1].split(",")))
    ops = []
    states = [dict(zip(inputs, ((1 << i, 0) for i in range(32)), strict=True))]
    for line in lines[1:-1]:
        kind, args = line.split()
        dst, *src = map(int, args.split(","))
        ops.append((kind, dst, src))
        mem = states[-1].copy()
        values = [mem[a] for a in src]
        if kind == "mul":
            assert all(not q for _, q in values)
            result = (0, wedge(values[0][0], values[1][0]))
        elif kind == "copy":
            result = values[0]
        else:
            result = tuple(a ^ b for a, b in zip(*values, strict=True))
        mem[dst] = result
        states.append(mem)

    expected = [sum(1 << COORD[4*i+k, 16+4*k+j] for k in range(4))
                for i in range(4) for j in range(4)]
    assert [states[-1][a] for a in outputs] == [(0, q) for q in expected]
    read_addrs = [a for _, _, src in ops for a in src] + outputs
    assert sum(1 + isqrt(a - 1) for a in read_addrs) == 665

    exact = {}
    live = set(outputs)
    for at in reversed(range(len(ops))):
        kind, dst, src = ops[at]
        if dst not in live:
            continue
        live.remove(dst)
        if not states[at + 1][dst][1]:
            continue
        if kind == "mul":
            exact[at] = tuple(src)
        else:
            live.update(a for a in src if states[at][a][1])
    assert len(exact) == 64
    linear = [{a: u for a, (u, q) in mem.items() if u and not q} for mem in states]
    for tier in TIERS:
        reference = charges(linear, [(i, *src) for i, src in exact.items()], tier)
        prior = {v for a, v in linear[0].items() if a <= tier}
        current = prior.copy()
        pending = set()
        deliveries = defaultdict(list)
        for at, (kind, dst, src) in enumerate(ops):
            demand = {linear[at][a] for a in exact.get(at, ())}
            after = {v for a, v in linear[at + 1].items() if a <= tier}
            entries = after - current
            for v in pending & (entries | demand):
                delivered = v in demand
                if v in entries and not delivered:
                    for j in range(at + 1, len(ops)):
                        if any(linear[j][a] == v for a in exact.get(j, ())):
                            delivered = True
                            break
                        if not any(a <= tier and w == v for a, w in linear[j+1].items()):
                            break
                if delivered:
                    assert v in prior
                    deliveries[v].append(at)
            prior.update(entries)
            prior.update(linear[at][a] for a in exact.get(at, ()) if a > tier)
            pending = (current - after) | (pending - after - demand)
            current = after
        for v, positions in deliveries.items():
            # Restoration is recorded as a write in the independent step scan,
            # and as the following state index in the episode implementation.
            assert positions == [p if v in linear[p].values() and
                                 any(linear[p][a] == v for a in exact.get(p, ()))
                                 else p - 1
                                 for (w, _), p in sorted(reference.items()) if w == v]
        assert sum(map(len, deliveries.values())) == len(reference)
        print(tier, len(reference), sorted(reference.items()))


if __name__ == "__main__":
    run(Path(__file__).resolve().parents[1] / "candidate/best_4x4.ir")
