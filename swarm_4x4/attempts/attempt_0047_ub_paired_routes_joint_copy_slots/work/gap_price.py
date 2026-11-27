"""Exactly check local same-gap permutations of copy routes surviving the native screen."""
import numpy as np
import itertools
import json
import multiprocessing as mp
from pathlib import Path
import time

import topology as t
from combine_neutral import load_seen, load_layout, shape_key

W = t.W


def reordered(pg, aggressive=False):
    for kind, positions_iter in itertools.groupby(range(len(pg.ops)), key=lambda i: pg.ops[i].code == "copy"):
        positions = list(positions_iter)
        if not kind or len(positions) < 2:
            continue
        copies = [pg.ops[i] for i in positions]
        local = {op.dest for op in copies}
        for order in itertools.permutations(copies):
            if list(order) == copies:
                continue
            ready = set()
            for op in order:
                if op.srcs[0] in local and op.srcs[0] not in ready:
                    break
                ready.add(op.dest)
            else:
                ops = pg.ops[:positions[0]] + list(order) + pg.ops[positions[-1]+1:]
                yield t.ea.canonicalize_ssa(t.ea.SSAProgram(ops, pg.outputs))
    if not aggressive:
        return
    # Move a stage across one arithmetic boundary into an adjacent copy run.
    # The adjacency test keeps this retry about interacting copies.
    for j, op in enumerate(pg.ops):
        if op.code != "copy":
            continue
        for sign in (-1, 1):
            k = j + sign
            if not (0 <= k < len(pg.ops)) or pg.ops[k].code == "copy":
                continue
            far = k + sign
            if not (0 <= far < len(pg.ops)) or pg.ops[far].code != "copy":
                continue
            arithmetic = pg.ops[k]
            if op.dest in arithmetic.srcs or arithmetic.dest in op.srcs:
                continue
            ops = pg.ops.copy()
            ops[j], ops[k] = ops[k], ops[j]
            changed = t.ea.canonicalize_ssa(t.ea.SSAProgram(ops, pg.outputs))
            yield changed
            yield from reordered(changed)


def solve(pg):
    assn, cost, opt = t.ea.solve_tier_exact(pg, max_tier=8, time_limit=.45, cutoff=667)
    ir = t.ea.emit_ir_from_ssa(pg, assn) if assn else None
    if ir:
        assert t.ea.verify_and_score_ir(ir) == cost
    return cost, opt, ir


class Reprice:
    def __init__(self):
        with (W/"layout0.data").open() as f:
            _, steps, nprice, tiers = map(int, f.readline().split())
            clocks = np.array(list(map(int, f.readline().split())), dtype=int)
            amounts = np.array([list(map(int, f.readline().split()))
                                for _ in range(steps*nprice)], dtype=int).reshape(nprice, steps, tiers)
        self.tiers = tiers
        self.constant = np.sum(amounts * (2*np.arange(tiers)+1), axis=(1,2))[:,None]
        self.prefix = np.concatenate((np.zeros((nprice,1,tiers), dtype=int),
                                      amounts.cumsum(axis=1)), axis=1)
        self.clocks = clocks

    def bounds(self, pg):
        size = 32 + len(pg.ops)
        w = np.zeros(size, dtype=int)
        b = np.zeros((3,size), dtype=int)
        e = np.zeros((3,size), dtype=int)
        gap = 0
        for copy, group in itertools.groupby(pg.ops, lambda op: op.code == "copy"):
            ops = list(group)
            if copy:
                g = gap*t.STRIDE
                offsets = np.array([clock-g for clock in self.clocks
                                    if g <= clock < g+t.ARITHMETIC])
                for i, op in enumerate(ops):
                    event = np.array([i+1, 145-len(ops)+i, int((i+1)*148/(len(ops)+1))]) + g
                    if len(offsets) == 1:
                        # Attach the baseline cut to the first, last or median read.
                        event[:] = g + offsets[0] + i - np.array([0,len(ops)-1,len(ops)//2])
                    b[:,op.dest] = event
                    e[:,op.srcs[0]] = event
                    w[op.srcs[0]] += 1
            else:
                for op in ops:
                    event = gap*t.STRIDE+t.ARITHMETIC
                    b[:,op.dest] = event
                    for src in op.srcs:
                        e[:,src] = event
                        w[src] += 1
                    gap += 1
        e[:,list(pg.outputs)] = gap*t.STRIDE+t.ARITHMETIC
        w[list(pg.outputs)] += 1
        low = np.searchsorted(self.clocks,b,side="right")
        high = np.searchsorted(self.clocks,e,side="right")
        adapted = self.prefix[:,high] - self.prefix[:,low]
        weights = w * t.SCALE
        costs = (np.arange(self.tiers)+1) * weights[:,None]
        scores = np.minimum((adapted+costs).min(axis=-1), (self.tiers+1)*weights).sum(axis=-1)
        return (scores-self.constant).max()


def main():
    start = time.monotonic()
    seen = load_seen()
    tests = []
    pricer = Reprice()
    pruned = 0
    for name in ("wide", "full", "pairs"):
        t.DATA = load_layout(0)
        for line in (W/f"{name}.txt").read_text().splitlines():
            lb, changes = t.load_job(line)
            pg = t.build(changes)
            for altered in reordered(pg, aggressive=lb <= 666*t.SCALE):
                key = shape_key(altered)
                if key in seen:
                    continue
                seen.add(key)
                new_bound = pricer.bounds(altered)
                if new_bound > 666*t.SCALE:
                    pruned += 1
                    continue
                tests.append((new_bound, altered))
    tests.sort(key=lambda pair: pair[0])
    print(f"{len(tests)} distinct interleavings passed; {pruned} excluded in {time.monotonic()-start:.3f}s", flush=True)
    best = 667
    with mp.Pool(2) as pool, (W/"gap_price.jsonl").open("w") as log:
        for i, (cost, opt, ir) in enumerate(pool.imap(solve, (p for _, p in tests), chunksize=4), 1):
            log.write(json.dumps({"cost":cost,"optimal":opt})+"\n")
            log.flush()
            if ir and cost < best:
                best = cost
                (W/"improved.ir").write_text(ir)
                (W/"gap_price_best.ir").write_text(ir)
                print(f"strict witness {cost} at {i}", flush=True)
    print(f"checked {len(tests)} in {time.monotonic()-start:.3f}s", flush=True)


if __name__ == "__main__":
    main()
