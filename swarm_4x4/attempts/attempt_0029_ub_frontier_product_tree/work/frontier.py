"""Cross a nonfinal output addition, change the moved product's tree, and recolor."""
from collections import Counter, defaultdict
from itertools import product
from multiprocessing import Pool
from pathlib import Path
import json
import sys
import time

W = Path(__file__).resolve().parent
A = W.parent.parent
sys.path.insert(0, str(next(A.glob('attempt_0009*/work'))))
import exact_alloc as ea
from functools import partial

# HiGHS uses a process-global scheduler. Bound it before the first LP.
_original_lp, _original_mip = ea.linprog, ea.milp
def _single_threaded(solver, *args, options=None, **kwargs):
    return solver(*args, options={**(options or {}), "threads": 1}, **kwargs)
ea.linprog = partial(_single_threaded, _original_lp)
ea.milp = partial(_single_threaded, _original_mip)

NAMES = ('incumbent', 'outer')


class Seed:
    def __init__(self, ir):
        self.pg, _ = ea.parse_ir_to_ssa(ir)
        self.ops = {o.dest: o for o in self.pg.ops}
        self.pos = {o.dest: 10*i for i, o in enumerate(self.pg.ops, 1)}
        self.copies = {i: [i] for i in range(32)}
        self.roots = {i: i for i in range(32)}
        for o in self.pg.ops:
            if o.code == 'copy':
                self.roots[o.dest] = root = self.roots[o.srcs[0]]
                self.copies[root].append(o.dest)
        self.parts = {}
        self.cuts = {}
        for idx, out in enumerate(self.pg.outputs):
            adds, muls = [], []
            def walk(v):
                o = self.ops[v]
                if o.code == 'mul':
                    muls.append(v)
                    return v
                assert o.code == 'add'
                adds.append(v)
                return frozenset(walk(s) for s in o.srcs)
            old = walk(out)
            adds.sort()
            muls.sort()
            self.parts[idx] = (muls, adds, old)
            self.cuts.update({v: idx for v in adds[:-1]})

    def jobs(self, radius):
        for idx, (muls, adds, _) in self.parts.items():
            for m in muls:
                for cut, owner in self.cuts.items():
                    if owner != idx and abs(cut-m)>radius:
                        continue
                    old = self.pos[m]
                    for dest in (self.pos[cut]-1, self.pos[cut]+1):
                        if (dest > self.pos[cut]) == (old > self.pos[cut]):
                            continue
                        # Adjacent displacement across the target is still a move.
                        for timing in ('anchored', 'eager'):
                            yield (idx, m, cut, dest, timing)

    def variants(self, idx, m, cut, dest, timing):
        muls, adds, original = self.parts[idx]
        base = [(self.pos[o.dest], o) for o in self.pg.ops if o.dest not in adds and o.dest != m]
        at = self.pos.copy()
        at[m] = dest
        routes = []
        for s in self.ops[m].srcs:
            eligible = [v for v in self.copies[self.roots[s]] if self.pos.get(v, 0) < dest]
            routes.append(tuple(dict.fromkeys(([s] if s in eligible else []) +
                                              [eligible[-1], eligible[0]])))
        route_options = list(product(*routes))
        for tree_id, tree in enumerate(ea.ALL_15_TREES):
            vals = muls + adds
            shape = muls[:]
            additions = []
            for j, (a,b) in enumerate(tree):
                lhs, rhs = vals[a], vals[b]
                v = adds[j]
                shape.append(frozenset((shape[a], shape[b])))
                earliest = max(at[lhs], at[rhs])+1
                if timing == 'anchored' or j == 2:
                    earliest = max(earliest, self.pos[v])
                at[v] = earliest
                additions.append((earliest, ea.SSAOp('add', v, (lhs, rhs))))
            if shape[-1] == original:
                continue
            if self.cuts[cut] == idx:
                old_count = sum(self.pos[v] < self.pos[m] for v in adds[:-1])
                new_count = sum(at[v] < dest for v in adds[:-1])
                if (dest > self.pos[m] and new_count <= old_count or
                    dest < self.pos[m] and new_count >= old_count):
                    continue
            for route_id, srcs in enumerate(route_options):
                moves = base + additions + [(dest, ea.SSAOp('mul', m, srcs))]
                refs = set(self.pg.outputs)
                kept = []
                for _, o in sorted(moves, key=lambda e:e[0], reverse=True):
                    if o.dest in refs:
                        refs.update(o.srcs)
                        kept.append(o)
                pg = ea.canonicalize_ssa(ea.SSAProgram(kept[::-1], self.pg.outputs))
                yield tree_id, route_id, pg


def save(pg, score, key, outdir, assignment):
    ir = ea.emit_ir_from_ssa(pg, assignment)
    assert ea.verify_and_score_ir(ir) == score
    path = outdir / ('_'.join(map(str, key)) + '.ir')
    path.write_text(ir)
    return path.name


def work(task):
    name, jobs, outdir, limit, prune = task
    ir = (W / (name+'.ir')).read_text()
    seed = Seed(ir)
    assert ea.verify_and_score_ir(ir) == (667 if name=='incumbent' else 671)
    scores = Counter()
    seen = set()
    results = []
    for job in jobs:
        for tree_id, route_id, pg in seed.variants(*job):
            key = (tuple((o.code,o.srcs) for o in pg.ops), tuple(pg.outputs))
            if key in seen:
                scores['duplicate'] += 1
                continue
            seen.add(key)
            assn, score, opt = ea.solve_tier_exact(pg, cutoff=prune, time_limit=limit)
            scores['optimal' if opt else 'filtered' if score < 10**9 else 'unresolved'] += 1
            if score < 10**9:
                scores[f'cost_{score}'] += 1
            if assn is not None:
                scores['feasible'] += 1
                if score <= 674:
                    path = save(pg, score, (name,*job,tree_id,route_id), outdir, assn)
                    results.append((score, path, opt))
    return dict(seed=name,jobs=len(jobs),counts=scores,verified=results)


if __name__ == '__main__':
    radius, workers = map(int, sys.argv[1:3])
    outdir = W / sys.argv[3]
    outdir.mkdir(exist_ok=True)
    tasks = []
    prune = int(sys.argv[4]) if len(sys.argv)>4 else None
    for name in NAMES:
        ir = (W / (name+'.ir')).read_text()
        seed = Seed(ir)
        assn, score, opt = ea.solve_tier_exact(seed.pg, time_limit=6)
        path = save(seed.pg, score, ('control_'+name,), outdir, assn)
        print(json.dumps(dict(control=name,canonical=ea.verify_and_score_ir(ir),
                              reallocated=score,optimal=opt,path=path)),flush=True)
        jobs = list(seed.jobs(radius))
        tasks += [(name,jobs[i:i+4],outdir,0.18,prune) for i in range(0,len(jobs),4)]
    import random
    random.Random(29).shuffle(tasks)
    with Pool(workers) as pool:
        for result in pool.imap_unordered(work, tasks):
            print(json.dumps(result),flush=True)
