"""Jointly assign shared addition slots via live-mask frontier enumeration."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import random
import sys

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
sys.path.insert(0, str(next(SWARM.glob("attempts/attempt_0075*/work"))))
import exact_alloc as ea


class Panel:
    def __init__(self, pg, outputs):
        sem = ea.decompile_semantics(pg)
        self.pg = pg
        self.outputs = tuple(outputs)
        self.slots = []
        self.fixed = []
        self.leaves = {}
        self.original = []
        for op in pg.ops:
            tag, c, mask = sem[op.dest]
            if tag == "C" and c in outputs and op.code == "add":
                self.slots.append(len(self.fixed))
                self.original.append((c, *sorted(sem[v][2] for v in op.srcs)))
            else:
                if tag == "C" and c in outputs:
                    assert op.code == "mul"
                    self.leaves[len(self.fixed)] = (c, mask, op.dest)
                self.fixed.append(op)

    def paths(self, slots, weights):
        count = len(self.fixed)
        events = sorted([(gap, 1, n) for n, gap in enumerate(slots)]
                        + [(idx + 1, 0, idx) for idx in self.leaves])
        pool = {c: set() for c in self.outputs}

        def visit(i, area, path):
            if i == len(events):
                if all(masks == {15} for masks in pool.values()):
                    yield area, path
                return
            gap, add, index = events[i]
            width = (events[i+1][0] if i+1 < len(events) else count+1) - gap

            def charge():
                return width * sum(weights[c] * (len(pool[c]) - (15 in pool[c]))
                                   for c in self.outputs)

            if not add:
                c, mask, _ = self.leaves[index]
                pool[c].add(mask)
                yield from visit(i+1, area + charge(), path)
                pool[c].remove(mask)
            else:
                for c in self.outputs:
                    for a, b in combinations(sorted(pool[c]), 2):
                        m = a | b
                        pool[c].difference_update((a,b))
                        pool[c].add(m)
                        yield from visit(i+1, area + charge(), path+((c,a,b),))
                        pool[c].remove(m)
                        pool[c].update((a,b))

        yield from visit(0, 0, ())

    def build(self, slots, path):
        values = {}
        ops = []
        cursor = 0
        for gap in range(len(self.fixed)+1):
            while cursor < len(slots) and slots[cursor] == gap:
                c, a, b = path[cursor]
                union = a | b
                dest = self.pg.outputs[c] if union == 15 else 1000+cursor
                ops.append(ea.SSAOp("add", dest, (values[c,a], values[c,b])))
                values[c,union] = dest
                cursor += 1
            if gap < len(self.fixed):
                ops.append(self.fixed[gap])
                if gap in self.leaves:
                    c, mask, dest = self.leaves[gap]
                    values[c,mask] = dest
        return ea.canonicalize_ssa(ea.SSAProgram(ops, self.pg.outputs))


def signature(path, c):
    return tuple(sorted((a,b) for d,a,b in path if d == c))


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--tries', type=int, default=32)
    p.add_argument('--radius', type=int, default=4)
    p.add_argument('--size', type=int, default=2)
    p.add_argument('--seed', type=int, default=395)
    p.add_argument('--anchor', default='control.ir')
    p.add_argument('--output', default='pilot.ir')
    p.add_argument('--require-balanced', action='store_true')
    args = p.parse_args()
    raw = (WORK/args.anchor).read_text()
    pg, _ = ea.parse_ir_to_ssa(raw)
    rng = random.Random(args.seed)
    seen = set()
    best = (999, 999)
    scores = Counter()
    for trial in range(args.tries):
        first = rng.randrange(16)
        near = [c for c in range(16) if c != first and
                (c//4 == first//4 or c%4 == first%4)]
        outputs = sorted([first, *rng.sample(near, args.size-1)])
        panel = Panel(pg, outputs)
        slots = panel.slots.copy()
        for i in rng.sample(range(len(slots)), rng.randrange(min(4,len(slots))+1)):
            slots[i] = max(0, min(len(panel.fixed), slots[i]+rng.randint(-args.radius,args.radius)))
        slots.sort()
        weights = {c: rng.randint(1,4) for c in outputs}
        options = []
        for score, path in panel.paths(slots, weights):
            trees = sum(signature(path,c) != signature(panel.original,c) for c in outputs)
            balanced = sum(a.bit_count() == b.bit_count() == 2 for _,a,b in path)
            if trees and (balanced or not args.require_balanced):
                options.append((score + rng.random()*6, path))
        for _, path in sorted(options)[:4]:
            if path == tuple(panel.original):
                continue
            key = tuple(outputs),tuple(slots),path
            if key in seen:
                continue
            seen.add(key)
            proposal = panel.build(slots,path)
            assign,cost,exact = ea.solve_tier_exact(proposal,max_tier=8,time_limit=.6)
            scores[cost,exact,bool(assign)] += 1
            end = len(panel.fixed)+1
            def area(cuts, route):
                return (sum(end-i-1 for i in panel.leaves)
                        - sum((end-gap)*(1+((a|b)==15))
                              for gap,(_,a,b) in zip(cuts,route)))
            delta = area(slots,path) - area(panel.slots,panel.original)
            if assign and (cost, delta) < best:
                best = cost,delta
                ir = ea.emit_ir_from_ssa(proposal,assign)
                assert ea.verify_and_score_ir(ir) == cost
                (WORK/args.output).write_text(ir)
                print('best', trial, outputs, slots, path, 'old',panel.slots,panel.original,
                      'score',cost,'exact',exact,'area delta',delta,flush=True)
    print('scores', sorted(scores.items()), flush=True)

if __name__ == '__main__':
    main()
