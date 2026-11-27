"""Exact-color schedule changes centered on output finalization."""
import argparse
import json
import multiprocessing as mp
from pathlib import Path
import sys

W = Path(__file__).resolve().parent
A = W.parents[1]
sys.path.insert(0, str(next(A.glob('attempt_0009*/work'))))
import exact_alloc as ea

SEED = next(A.glob('attempt_0029*/work/best_moved_outer.ir'))
BASE, _ = ea.parse_ir_to_ssa(SEED.read_text())
ORDER = {op.dest:i for i,op in enumerate(BASE.ops)}
SEM = ea.decompile_semantics(BASE)

def score(job):
    desc, pg, cutoff = job
    pg = ea.canonicalize_ssa(pg)
    assignment, cost, optimal = ea.solve_tier_exact(pg, cutoff=cutoff, max_tier=7, time_limit=1)
    ir = ea.emit_ir_from_ssa(pg, assignment) if assignment else None
    if ir:
        assert ea.verify_and_score_ir(ir) == cost
    return desc, cost, optimal, ir

def final_moves(pg, cutoff):
    pos = {op.dest:i for i,op in enumerate(pg.ops)}
    for c, v in enumerate(pg.outputs):
        old = pos[v]
        op = pg.ops[old]
        ready = max(pos[s] for s in op.srcs) + 1
        for new in range(ready, len(pg.ops)):
            if new == old:
                continue
            ops = pg.ops.copy()
            ops.insert(new, ops.pop(old))
            yield dict(output=c, old=old+1, new=new+1), ea.SSAProgram(ops, pg.outputs), cutoff

def run(jobs, label, workers):
    path = W / f'{label}.jsonl'
    best = float('inf')
    with path.open('w') as log, mp.Pool(workers) as pool:
        for desc, cost, optimal, ir in pool.imap_unordered(score, jobs, chunksize=2):
            print(json.dumps(dict(desc=desc, cost=cost, optimal=optimal, witness=bool(ir))), file=log, flush=True)
            if ir and cost < best:
                best = cost
                (W / f'{label}_best.ir').write_text(ir)
                (W / f'{label}_best.json').write_text(json.dumps(dict(desc=desc,cost=cost,optimal=optimal))+'\n')
                print(label, best, desc, flush=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--workers', type=int, default=4)
    parser.add_argument('--mode', choices=['first','final'], default='first')
    args = parser.parse_args()
    jobs = list(final_moves(BASE, None))
    if args.mode == 'first':
        print('control', score(({}, BASE, None))[:3], flush=True)
        jobs = [j for j in jobs if j[0]['new'] < j[0]['old']]
    else:
        jobs = [j for j in jobs if j[0]['new'] > j[0]['old']]
    run(jobs, args.mode, args.workers)
