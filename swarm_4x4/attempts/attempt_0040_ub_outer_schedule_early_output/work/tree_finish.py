"""Advance final-product consumers and test alternative reduction trees."""
import argparse
import itertools
import random
from early import BASE, W, ea, run

def variants(pg, cutoff, count, seed):
    rng = random.Random(seed)
    sem = ea.decompile_semantics(pg)
    pos = {op.dest:i for i,op in enumerate(pg.ops)}
    prod = {c:[] for c in range(16)}
    for op in pg.ops:
        if op.code=='mul':
            prod[sem[op.dest][1]].append(pos[op.dest])
    def choices(c):
        old = pos[pg.outputs[c]]
        backlog = old - prod[c][-1] - 1
        for t, delays in itertools.product(range(15), ((0,0,0),(1,0,0),(0,1,0),(2,2,0),(4,0,0),(0,4,0),(8,8,0))):
            yield (t,*delays)
        if backlog > 0:
            for t in range(15):
                yield (t,0,0,1)
    def job(choices):
        new = ea.rebuild_reduction_trees(pg, choices)
        return dict(trees=choices), new, cutoff
    if not count:
        for c in range(16):
            for params in choices(c):
                yield job({c:params})
    else:
        opts = [list(choices(c)) for c in range(16)]
        for _ in range(count):
            targets = rng.sample(range(16),rng.choices([2,3,4],[8,2,1])[0])
            yield job({c:rng.choice(opts[c]) for c in targets})

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--seed-ir')
    p.add_argument('--count', type=int, default=0)
    p.add_argument('--random-seed',type=int, default=40)
    p.add_argument('--cutoff',type=int, default=671)
    p.add_argument('--label', default='trees')
    p.add_argument('--workers',type=int, default=2)
    a = p.parse_args()
    pg = BASE if not a.seed_ir else ea.parse_ir_to_ssa((W/a.seed_ir).read_text())[0]
    run(variants(pg,a.cutoff,a.count,a.random_seed),a.label,a.workers)
