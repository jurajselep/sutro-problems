"""Explore mixed two-coordinate tiles of the reverse-mode product stream."""
from collections import defaultdict
from itertools import permutations, product
import json
import random
import time

from adjoint import WORK, SSAOp, SSAProgram, canonicalize_ssa, derive, measure, lower
from panels import routes_for

def orders(terms):
    rng = random.Random(117)
    def coord(term):
        return (term[1] // 4, term[1] % 4, term[3] % 4)
    ranks = [{}, {}, {}]
    for term in terms:
        for rank, value in zip(ranks, coord(term)):
            rank.setdefault(value, len(rank))
    settings = list(product(permutations(range(3)), range(3), (False, True), (False, True)))
    rng.shuffle(settings)
    for axes, split, snake, phase in settings:
        def key(term):
            cell = coord(term)
            coords = [ranks[a][cell[a]] for a in axes]
            high = coords[split] // 2
            coords[split] %= 2
            if phase and split == 0:
                coords[1] = 3 - coords[1] if high else coords[1]
            elif phase:
                coords[0] = 3 - coords[0]
            if snake:
                coords[-1] = (1 if axes[-1] == axes[split] else 3) - coords[-1] if coords[1] % 2 else coords[-1]
            return high, *coords
        yield (axes, split, snake, phase), sorted(terms, key=key)

def stagger(terms, routes, batching):
    """Cluster additions after the final multiply sharing a staged operand."""
    captures = defaultdict(list)
    aliases = {}
    endpoints = list(range(64))
    for value, anchor, uses in routes:
        captures[anchor].append((value, uses))
        for used in uses:
            endpoints[used] = max(endpoints[used], uses[-1])
    ops = []
    partial = [None] * 16
    queued = defaultdict(list)
    def emit(op, *sources):
        value = 32 + len(ops)
        ops.append(SSAOp(op, value, sources))
        return value
    for pos, (_, left, right, target) in enumerate(terms):
        for value, uses in captures[pos]:
            staged = emit("copy", value)
            for used in uses:
                aliases[value, used] = staged
        result = emit("mul", aliases.get((left, pos), left), aliases.get((right, pos), right))
        when = endpoints[pos] if batching else pos
        queued[when].append((target, result))
        for output, term in queued[pos]:
            prev = partial[output]
            partial[output] = term if prev is None else emit("add", prev, term)
    return canonicalize_ssa(SSAProgram(ops, tuple(partial)))

def run(seconds):
    terms = derive((WORK / "incumbent.ir").read_text())
    start = time.monotonic()
    best = 692
    seen = set()
    for key, perm in orders(terms):
        sig = tuple(t[0] for t in perm)
        if sig in seen:
            continue
        seen.add(sig)
        for side in ((1,), (2,), (1, 2)):
            for gaps, batching in ((1, False), (3, False), (3, True)):
                routes = routes_for(perm, side, False, gaps)
                program = stagger(perm, routes, batching)
                cost, exact, ir = measure(program, limit=.35, cutoff=best+1)
                print(key, side, gaps, batching, len(routes), cost, exact, bool(ir), flush=True)
                if ir and cost <= best:
                    target = WORK / f"tile_{len(seen)}_{side}_{gaps}_{batching}.ir"
                    target.write_text(ir)
                    if cost < best:
                        best = cost
                        (WORK / "tile_best.ir").write_text(ir)
                        print("BEST", cost, target, flush=True)
                if time.monotonic() - start > seconds:
                    return

if __name__ == "__main__":
    import sys
    run(float(sys.argv[1]))
