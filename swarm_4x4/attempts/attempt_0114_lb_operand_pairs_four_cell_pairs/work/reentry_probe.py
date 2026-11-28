"""Replay actual polynomial directions and construct projected no-loss witnesses."""
from collections import Counter, defaultdict
from math import isqrt
from pathlib import Path
from sys import argv

WORK = Path(__file__).resolve().parent


def replay(path):
    initial, *body, outputs = path.read_text().splitlines()
    initial = list(map(int, initial.split(",")))
    live = set(map(int, outputs.split(",")))
    mem = {address: Counter({(i,): 1}) for i, address in enumerate(initial)}
    steps = []
    read_cost = sum(1 + isqrt(a - 1) for a in live)
    for line in body:
        kind, operands = line.split()
        dst, *srcs = map(int, operands.split(","))
        args = [mem[a] for a in srcs]
        read_cost += sum(1 + isqrt(a - 1) for a in srcs)
        if kind == "copy":
            result = args[0]
        elif kind == "mul":
            result = Counter()
            for x, a in args[0].items():
                for y, b in args[1].items():
                    result[tuple(sorted(x + y))] += a * b
        else:
            result = args[0].copy()
            (result.update if kind == "add" else result.subtract)(args[1])
        result = Counter({m: c for m, c in result.items() if c})
        assert all(len(m) <= 2 for m in result)
        steps.append((kind, dst, srcs, args, result))
        mem[dst] = result
    for ij, addr in enumerate(map(int, outputs.split(","))):
        i, j = divmod(ij, 4)
        assert mem[addr] == Counter({(4*i+k, 16+4*k+j): 1 for k in range(4)})

    def q_nonzero(poly):
        return any(len(m) == 2 and m[0] != m[1] and c % 2 for m, c in poly.items())

    def direction(poly):
        if q_nonzero(poly):
            return None
        return sum(1 << m[0] for m, c in poly.items() if len(m) == 1 and c % 2) or None

    exact = set()
    for t in reversed(range(len(steps))):
        kind, dst, srcs, args, result = steps[t]
        if dst not in live:
            continue
        live.remove(dst)
        if kind == "mul":
            if q_nonzero(result):
                exact.add(t)
        elif q_nonzero(result):
            live.update(a for a, p in zip(srcs, args) if q_nonzero(p))
    print(f"IR cost={read_cost}, exact products={len(exact)}")
    for size in (1, 4, 9, 16, 25):
        cells = {addr: 1 << i for i, addr in enumerate(initial) if addr <= size}
        tokens = [(-1, cells.get(a, 0)) for a in range(1, size + 1)]
        charged = set()
        lost = {}
        awaiting_demand = {}
        stats = Counter()
        for t, (kind, dst, srcs, args, result) in enumerate(steps):
            # Product reads use the pre-write state, including aliased sources.
            if t in exact:
                for addr, value in zip(srcs, args):
                    lin = direction(value)
                    if addr > size:
                        tokens.append((t, lin))
                    if lin in lost:
                        assert addr > size
                    if lin in awaiting_demand:
                        charge, loss, restoration = awaiting_demand.pop(lin)
                        event = t if restoration is None else restoration
                        assert (event, lin) in tokens and (event, lin) not in charged
                        assert any(earlier <= loss and other == lin for earlier, other in tokens)
                        charged.add((event, lin))
                        stats[charge] += 1
                        print(f"  S={size} {charge}: direction={lin:#010x}, loss={loss+1}, charge={event+1}, use={t+1}")
            if dst > size:
                continue
            old = cells.get(dst)
            new = direction(result)
            cells[dst] = new
            if new is not None and (kind in ("add", "sub") or (kind == "copy" and srcs[0] > size)):
                tokens.append((t, new))
            if old is not None and old not in cells.values():
                assert old not in lost
                lost[old] = t
                awaiting_demand[old] = ("expensive", t, None)
                stats["losses"] += 1
            if new in lost:
                if new in awaiting_demand:
                    awaiting_demand[new] = ("reentry", lost[new], t)
                del lost[new]
        repeats = len(tokens) - len({lin for _, lin in tokens})
        assert stats["expensive"] + stats["reentry"] <= repeats
        print(f"S={size}, {dict(stats)}, repeated Hall tokens={repeats}")


if __name__ == "__main__":
    replay(Path(argv[1]) if len(argv) == 2 else WORK.parent / "candidate" / "best_4x4.ir")
