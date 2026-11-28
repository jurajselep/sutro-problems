"""Versioned backward slice and exact linear/quadratic cut audit."""
from collections import Counter, defaultdict
from pathlib import Path
import sys


def load(path):
    lines = [line.strip() for line in Path(path).read_text().splitlines() if line.strip()]
    addresses = lambda line: tuple(map(int, line.split(",")))
    ops = [(op, *addresses(args)) for op, args in (line.split() for line in lines[1:-1])]
    return addresses(lines[0]), ops, addresses(lines[-1])


def scan(path, thresholds):
    inputs, ops, outputs = load(path)
    reaching = {a: -i - 1 for i, a in enumerate(inputs)}
    stores = {v: a for a, v in reaching.items()}
    evictions, incoming = [], []
    for step, (_, dst, *sources) in enumerate(ops):
        incoming.append(tuple((a, reaching[a]) for a in sources))
        evictions.append(reaching.get(dst))
        reaching[dst] = step
        stores[step] = dst

    uses = defaultdict(list)
    for a in outputs:
        uses[reaching[a]].append((len(ops), a))
    for step in reversed(range(len(ops))):
        if uses[step]:
            for src, version in incoming[step]:
                uses[version].append((step, src))
    print(f"{path}: {len(ops)} instructions, {sum(bool(uses[i]) for i in range(len(ops)))} in final slice")

    for cap in thresholds:
        reaching = {a: -i - 1 for i, a in enumerate(inputs)}
        frontier = set(reaching.values())
        first = {}
        for step, (op, dst, *_) in enumerate(ops):
            old = evictions[step]
            if old is not None:
                frontier.remove(old)
            reaching[dst] = step
            frontier.add(step)
            if dst > cap or old is None or not uses[old]:
                continue
            if max(t for t, _ in uses[old]) < step:
                continue
            first.setdefault("read-at-overwrite", (step, old, max(uses[old])))
            # Walk only final-slice descendants of the displaced definition.
            family, pending = {old}, [old]
            while pending:
                for t, _ in uses[pending.pop()]:
                    if t < len(ops) and t not in family:
                        family.add(t)
                        pending.append(t)
            carriers = sorted((stores[v], v, max(uses[v])) for v in frontier & family
                              if uses[v] and max(uses[v])[0] > step)
            post_expensive = sorted({(t, a) for v in family for t, a in uses[v]
                                     if t > step and a > cap})
            first.setdefault("carriers", (step, carriers, post_expensive[:4]))
            if carriers and carriers[0][0] > cap:
                first.setdefault("all carriers expensive", (step, carriers))
        print(f"  cap={cap}: {first}")


if __name__ == "__main__":
    scan(sys.argv[1], [int(s) for s in sys.argv[2:]] or [1, 4, 9, 16, 25])
