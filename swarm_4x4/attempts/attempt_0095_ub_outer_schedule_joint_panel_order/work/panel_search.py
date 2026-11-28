"""Mutate reduction trees and joint add placements on a fixed mul/copy skeleton."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import random
import sys
import time

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
sys.path[:0] = [str(ROOT.parent), str(next((W.parents[1]).glob('attempt_0075*/work')))]
import exact_alloc as ea


class PanelSearch:
    def __init__(self, ir):
        self.base, self.address = ea.parse_ir_to_ssa(ir)
        sem = ea.decompile_semantics(self.base)
        ordered = [[[], []] for _ in range(16)]
        self.fixed = []
        self.gaps = {}
        for step, op in enumerate(self.base.ops):
            if op.code != 'add':
                self.fixed.append(op)
            if op.code != 'copy':
                output = sem[op.dest][1]
                ordered[output][op.code == 'add'].append(op)
            self.gaps[op.dest] = (len(self.fixed), step)
        self.rows = []
        original = []
        for products, adds in ordered:
            values = [op.dest for op in products + adds]
            operands = [tuple(sorted(values.index(s) for s in op.srcs)) for op in adds]
            trees = [tuple(tuple(sorted(pair)) for pair in tree) for tree in ea.ALL_15_TREES]
            perm = range(7)
            if tuple(operands) not in trees:
                perm = [0, 1, 2, 3, 5, 4, 6]
                values = [values[i] for i in perm]
                operands = [tuple(sorted(values.index(s) for s in adds[i-4].srcs)) for i in perm[4:]]
            self.rows.append(values)
            original.append((trees.index(tuple(operands)), *(self.gaps[v] for v in values[4:])))
        self.original = tuple(original)
        self.min_gap = [min(self.gaps[v][0] for v in row) for row in self.rows]
        self.max_gap = [max(self.gaps[v][0] for v in row[:4]) for row in self.rows]
        self.panels = [tuple(range(i, i+4)) for i in range(0,16,4)]
        self.panels += [tuple(range(i,16,4)) for i in range(4)]
        self.panels += [(a,b,c,d) for a,b,c,d in ((4,5,6,7),(8,9,10,11),(5,6,9,10),(4,6,8,10),(0,4,8,12),(1,5,9,13))]

    def build(self, state):
        steps = [(self.gaps[op.dest], op) for op in self.fixed]
        for row, (tree, *slots) in zip(self.rows, state):
            for i, (slot, (a, b)) in enumerate(zip(slots, ea.ALL_15_TREES[tree])):
                steps.append((slot, ea.SSAOp('add', row[i+4], (row[a],row[b]))))
        steps.sort(key=lambda pair: pair[0])
        return ea.canonicalize_ssa(ea.SSAProgram([op for _,op in steps], self.base.outputs))

    def choose(self, output, tree, slots, rng, delays):
        row = self.rows[output]
        ready = [self.gaps[v][0] for v in row[:4]]
        for j,(a,b) in enumerate(ea.ALL_15_TREES[tree]):
            earliest = max(ready[a],ready[b])
            if slots is None:
                gap = earliest + max(0, rng.choice(delays))
            else:
                gap = max(earliest, slots[j][0] + rng.choice(delays))
            ready.append(min(gap,len(self.fixed)))
        # Place same-gap additions in dependency order; priorities interleave outputs.
        priorities = sorted(rng.sample(range(len(self.base.ops)+1, 2000),3))
        return (tree, *((g,p) for g,p in zip(ready[4:],priorities)))

    def pressure(self, state):
        """Peak and area of live unfinished output values at skeleton cuts."""
        delta = [0] * (len(self.fixed)+1)
        for row, (_, *slots) in zip(self.rows,state):
            for v in row[:4]:
                delta[self.gaps[v][0]] += 1
            for g, _ in slots[:2]:
                delta[g] -= 1
            delta[slots[2][0]] -= 2
        live = peak = area = 0
        for change in delta:
            live += change
            peak = max(peak, live)
            area += live
        return peak, area


def run(args):
    rng = random.Random(args.seed)
    search = PanelSearch(args.anchor.read_text())
    score = ea.verify_and_score_ir(args.anchor.read_text())
    best = 10**9
    states = [(score, search.original)]
    seen = set()
    counts = Counter()
    deadline = time.monotonic()+args.seconds
    iteration = 0
    while time.monotonic() < deadline and (not args.limit or iteration < args.limit):
        iteration += 1
        if iteration == 1 or rng.random() < .23:
            _, parent = states[0]
        else:
            _, parent = rng.choice(states)
        if iteration <= 16*14:
            out, rank = divmod(iteration-1,14)
            tree = [t for t in range(15) if t != parent[out][0]][rank]
            variants = [tuple(search.choose(i, tree, parent[i][1:] if k else None,
                                           rng,[0]) if i == out else p
                              for i,p in enumerate(parent)) for k in (0,1)]
        else:
            panel = rng.choice(search.panels)
            outputs = rng.sample(panel, rng.choices((1,2,3,4),(4,5,2,1))[0])
            variants = []
            for _ in range(12):
                state = list(parent)
                for out in outputs:
                    old, *slots = parent[out]
                    tree = rng.randrange(15) if rng.random()<.72 else old
                    state[out] = search.choose(out,tree,slots if rng.random()<.68 else None,
                                               rng,[-4,-2,-1,0,0,0,1,2,4])
                variants.append(tuple(state))
            variants.sort(key=search.pressure)
            variants = variants[:2] if rng.random()<.85 else variants[2:4]
        for state in variants:
            prog = search.build(state)
            key = tuple((o.code,o.srcs) for o in prog.ops), prog.outputs
            if key in seen:
                continue
            seen.add(key)
            placement, cost, optimum = ea.solve_tier_exact(
                prog, cutoff=min(best+4, score+5), max_tier=7, time_limit=.25)
            counts[cost] += 1
            counts['placed'] += bool(placement)
            counts['optimal'] += optimum
            if placement and cost < best:
                ir = ea.emit_ir_from_ssa(prog, placement)
                assert ea.verify_and_score_ir(ir) == cost
                best = cost
                (W / f'{args.prefix}_best.ir').write_text(ir)
                print('best', cost, optimum, 'at', iteration, search.pressure(state),
                      'changed trees', [i for i in range(16) if state[i][0] != search.original[i][0]],
                      flush=True)
            if iteration > 224 and placement and cost <= score+1:
                states.append((cost,state))
                if len(states)>64:
                    states.pop(rng.randrange(1,len(states)))
        if iteration % 200 == 0:
            print(iteration,len(seen),dict(counts),flush=True)
    print('done',iteration,len(seen),dict(counts),flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--anchor',type=Path,default=W/'control.ir')
    p.add_argument('--seconds',type=int,default=45)
    p.add_argument('--limit',type=int,default=0)
    p.add_argument('--seed',type=int,default=95)
    p.add_argument('--prefix',default='probe')
    run(p.parse_args())
