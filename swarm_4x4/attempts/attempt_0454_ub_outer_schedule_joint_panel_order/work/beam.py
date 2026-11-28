"""Sample joint add schedules with an event-driven beam and convex live pressure."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import random
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parents[2].glob('attempts/attempt_0395*/work'))))
from panel import Panel, ea, signature


def search(panel, rng, width, radius, stress):
    outputs = panel.outputs
    refs = {c: [g for g, (d, _, _) in zip(panel.slots, panel.original) if c == d]
            for c in outputs}
    n = len(panel.fixed)
    idx = {c: i for i, c in enumerate(outputs)}
    leaves = {g + 1: (idx[c], m) for g, (c, m, _) in panel.leaves.items()}
    fixed_pg = panel.pg
    _, births, deaths, reads, _, _ = ea.extract_liveness_and_cliques(fixed_pg)
    fixed_ids = set(range(32))
    for op in panel.fixed:
        if op.code != 'add' and all(op.dest != item[2] for item in panel.leaves.values()):
            fixed_ids.add(op.dest)
        elif op.code == 'add':
            fixed_ids.add(op.dest)
    # Map fixed-cut samples back into the control, keeping completed outputs resident.
    inverse = {op.dest: i + 1 for i, op in enumerate(fixed_pg.ops)}
    background = [sum(births[v] < g <= deaths[v] for v in fixed_ids) for g in
                  [1] + [inverse[op.dest] + 1 for op in panel.fixed]]
    events = sorted(set(leaves) | {0, n} |
                    {x for rs in refs.values() for g in rs
                     for x in range(max(0, g-radius), min(n, g+radius)+1)})
    candidates = [(0., ((),)*len(outputs), (0,)*len(outputs), ())]
    sample = {(g,c,a,b): rng.uniform(-stress,stress)
              for g in events for c in outputs
              for a in range(1,15) for b in range(a+1,16) if not a&b}
    delay = rng.uniform(.05, .55)
    slope = rng.uniform(.0,.22)
    full = tuple((15,) for _ in outputs)
    for j, g in enumerate(events):
        if g in leaves:
            i, mask = leaves[g]
            candidates = [(score, state[:i] + (tuple(sorted((*state[i], mask))),)
                            + state[i+1:], steps, route)
                           for score, state, steps, route in candidates]
        dt = events[j+1]-g if j+1 < len(events) else 0
        # Beam pruning at each micro-step retains multiple topologies per partition.
        finished = []
        layer = candidates
        for _ in range(1+3*len(outputs)):
            advanced = []
            for score, state, steps, route in layer:
                live = sum(len(s) for s in state)
                if all(k==3 or g<refs[c][k]+radius for c,k in zip(outputs,steps)) or state == full:
                    pressure = live + slope*max(0, live+background[g]-34)**2
                    finished.append((score + dt*pressure, state, steps, route))
                for i, (c, k, masks) in enumerate(zip(outputs, steps, state)):
                    if k == 3 or abs(g-refs[c][k]) > radius:
                        continue
                    for a,b in combinations(masks,2):
                        new = tuple(sorted([m for m in masks if m not in (a,b)] + [a|b]))
                        advanced.append((score + delay*abs(g-refs[c][k])+sample[g,c,a,b],
                                         state[:i]+(new,)+state[i+1:],
                                         steps[:i]+(k+1,)+steps[i+1:],
                                         route+((g,c,a,b),)))
            if not advanced:
                break
            layer = sorted(advanced)[:width]
        candidates = sorted(finished)[:width]
        if not candidates:
            break
    return [route for _,state,_,route in candidates if state == full]


def area(panel, slots, path):
    return (sum(len(panel.fixed)-i for i in panel.leaves)
            - sum(len(panel.fixed)+1-g for g in slots))


def span(pg):
    _, b, d, _, _, _ = ea.extract_liveness_and_cliques(pg)
    return sum(y-x for x,y in zip(b,d))


def run(args):
    rng = random.Random(args.seed)
    paths = [WORK / s for s in args.anchors]
    starts = [ea.parse_ir_to_ssa(p.read_text())[0] for p in paths]
    pool = starts[:]
    best = (999,99999)
    counts = Counter()
    seen = set()
    for trial in range(args.trials):
        pg = rng.choice(starts if trial%4==0 else pool)
        a = rng.randrange(16)
        choices = [x for x in range(16) if x!=a and
                   (x%4==a%4 or x//4==a//4 or trial%3==1)]
        outputs = sorted([a,*rng.sample(choices,args.size-1)])
        panel = Panel(pg,outputs)
        for route in search(panel,rng,args.width,args.radius,args.stress)[:args.keep]:
            slots, path = zip(*[(g,(c,a,b)) for g,c,a,b in route])
            changed = sum(signature(path,c)!=signature(panel.original,c) for c in outputs)
            if not changed:
                continue
            out = panel.build(slots,path)
            key = tuple((op.code,op.srcs) for op in out.ops), out.outputs
            if key in seen:
                continue
            seen.add(key)
            place, score, exact = ea.solve_tier_exact(out,max_tier=8,time_limit=.45)
            counts[score,exact] += 1
            if place and score <= 665:
                pool.append(out)
                if len(pool)>40:
                    pool.pop(rng.randrange(len(starts),len(pool)))
            if place and (score,span(out)) < best:
                best = (score,span(out))
                ir = ea.emit_ir_from_ssa(out,place)
                assert ea.verify_and_score_ir(ir) == score
                (WORK/args.output).write_text(ir)
                print('best',trial, best, 'panel',outputs,'changed',changed,'area',
                      area(panel,panel.slots,panel.original),area(panel,slots,path),route,flush=True)
        if trial%50==49:
            print('progress',trial+1,dict(counts),flush=True)
    print('final',dict(counts),flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--anchors',nargs='+',default=['control.ir'])
    p.add_argument('--output',default='pilot.ir')
    p.add_argument('--seed',type=int,default=454)
    p.add_argument('--trials',type=int,default=32)
    p.add_argument('--radius',type=int,default=4)
    p.add_argument('--size',type=int,default=2)
    p.add_argument('--width',type=int,default=12)
    p.add_argument('--keep',type=int,default=4)
    p.add_argument('--stress',type=float,default=2)
    run(p.parse_args())
