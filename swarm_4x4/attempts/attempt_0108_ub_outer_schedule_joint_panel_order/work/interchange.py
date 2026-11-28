"""Move one contraction panel across an incumbent boundary, retaining the SSA graph."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import random
import sys
import time

W = Path(__file__).resolve().parent
SWARM = W.parents[2]
sys.path[:0] = [str(SWARM.parent), str(next(SWARM.glob('attempts/attempt_0075*/work')))]
import exact_alloc as ea

base, _ = ea.parse_ir_to_ssa((W/'control.ir').read_text())
sem = ea.decompile_semantics(base)
ops = base.ops
index = {op.dest: i for i, op in enumerate(ops)}
uses = defaultdict(list)
panels = defaultdict(list)
for i, op in enumerate(ops):
    for src in op.srcs:
        uses[src].append(i)
    if op.code == 'mul':
        _, out, bit = sem[op.dest]
        panels[(bit.bit_length()-1, out % 4)].append(i)
groups = list(panels.values())

def make(muls, cut, eager):
    moved = set(muls)
    def payload(i):
        for src in ops[i].srcs:
            dep = index.get(src, -1)
            if dep >= cut and dep not in moved:
                if ops[dep].code != 'copy':
                    raise ValueError(dep)
                moved.add(dep)
                payload(dep)
    for i in muls:
        payload(i)

    if eager:
        for i in range(cut, len(ops)):
            op = ops[i]
            if op.code == 'add' and any(index.get(v) in moved for v in op.srcs):
                if all(index.get(v, -1) < cut or index[v] in moved for v in op.srcs):
                    moved.add(i)
    if not any(i >= cut for i in moved):
        return
    order = list(range(cut)) + sorted(moved) + [i for i in range(cut, len(ops)) if i not in moved]
    if len(order) != len(ops):
        return
    pos = {i: j for j, i in enumerate(order)}
    if not any(len([i for i in steps if ops[i].code == 'mul']) >= 2 and
               max(pos[i] for i in steps) < max(steps)
               for v, steps in uses.items() if sem[v][0] in ('A', 'B')):
        return
    return order

def search(args):
    deadline = time.monotonic() + args.seconds
    rng = random.Random(108)
    tasks = []
    for left, first in enumerate(groups[:-1]):
        for right in range(left+1, min(len(groups), left+args.span+1)):
            second = groups[right]
            for count in range(1,5):
                for subset in combinations(second, count):
                    for cut in range(max(0,first[0]-2),first[-1]+2):
                        if cut <= subset[0]:
                            for eager in (False, True):
                                tasks.append((subset, cut, eager))
    rng.shuffle(tasks)
    first = (tuple(groups[10]), groups[9][0]-1, True)
    tasks.insert(0, first)
    best = 10**9
    seen = set()
    stats = Counter()
    for subset, cut, eager in tasks:
        if time.monotonic() >= deadline or (args.limit and len(seen) >= args.limit):
            break
        order = make(subset, cut, eager)
        if order is None or tuple(order) in seen:
            continue
        seen.add(tuple(order))
        trace = ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order], base.outputs))
        alloc, score, exact = ea.solve_tier_exact(trace, max_tier=7,
                                                  time_limit=.8)
        stats['optimized' if exact else 'unresolved'] += 1
        if alloc is not None:
            ir = ea.emit_ir_from_ssa(trace, alloc)
            assert ea.verify_and_score_ir(ir) == score
            stats[score] += 1
            if score < best:
                best = score
                (W / f'{args.prefix}_best.ir').write_text(ir)
                print('best', best, 'subset', subset, 'cut', cut, 'eager', eager,
                      'exact', exact, flush=True)
                if args.limit == 1:
                    print('release', [(sem[v], v, max(steps), max(order.index(i) for i in steps))
                            for v,steps in uses.items() if sem[v][0] in ('A','B') and
                            max(order.index(i) for i in steps)<max(steps)],flush=True)
        if len(seen) % 100 == 0:
            print('progress',len(seen), sorted(stats.items(),key=lambda row:str(row[0])),flush=True)
    print('done',len(seen),dict(stats),flush=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--span', type=int, default=1)
    parser.add_argument('--seconds', type=int, default=120)
    parser.add_argument('--limit', type=int, default=0)
    parser.add_argument('--prefix', default='interchange')
    search(parser.parse_args())
