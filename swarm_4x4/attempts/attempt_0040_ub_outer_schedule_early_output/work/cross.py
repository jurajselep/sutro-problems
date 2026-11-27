"""Sweep instruction block moves across a finalization, then beam-search ties."""
import argparse
from collections import Counter
from pathlib import Path
import json
from early import W, ea, score
import multiprocessing as mp
import random

def move_jobs(pg, cutoff, width, lengths):
    n = len(pg.ops)
    finals = {i for i,op in enumerate(pg.ops) if op.dest in pg.outputs}
    old = tuple(op.dest for op in pg.ops)
    seen = set()
    for cut in sorted(finals):
        for start in range(max(0,cut-width),min(cut+width+1,n)):
            for size in lengths:
                stop = start+size
                if stop>n:
                    continue
                block = pg.ops[start:stop]
                remaining = pg.ops[:start]+pg.ops[stop:]
                for target in range(max(0,start-width), min(n-size,start+width)+1):
                    if target == start or not min(target,start)<=cut<max(target,start)+size:
                        continue
                    new = remaining[:target]+block+remaining[target:]
                    if all(new[i].dest==old[i] for i in finals):
                        continue
                    key = tuple(op.dest for op in new)
                    if key in seen:
                        continue
                    defined = set(range(32))
                    for op in new:
                        if not all(s in defined for s in op.srcs):
                            break
                        defined.add(op.dest)
                    else:
                        seen.add(key)
                        yield dict(start=start+1, size=size, target=target+1),ea.SSAProgram(new,pg.outputs),cutoff

def key(pg):
    pg = ea.canonicalize_ssa(pg)
    sem=ea.decompile_semantics(pg)
    return tuple((sem[o.dest],tuple(sorted(o.srcs))) for o in pg.ops)

def beam(args):
    seed = (W/args.seed).read_text()
    parents = [dict(ir=seed,path=[])]
    rng = random.Random(args.random_seed)
    seen = {key(ea.parse_ir_to_ssa(seed)[0])}
    best = ea.verify_and_score_ir(seed)
    logs = (W/(args.label+'.jsonl')).open('w')
    with logs, mp.Pool(args.workers) as pool:
        for step in range(args.steps):
            jobs = []
            for i,parent in enumerate(parents):
                pg,_ = ea.parse_ir_to_ssa(parent['ir'])
                for desc,new,cutoff in move_jobs(pg,best+1,args.width,args.lengths):
                    k = key(new)
                    if k not in seen:
                        jobs.append((dict(parent=i,**desc),new,cutoff))
                        seen.add(k)
            rng.shuffle(jobs)
            jobs = jobs[:args.limit]
            viable = []
            for desc,cost,optimal,ir in pool.imap_unordered(score,jobs,chunksize=2):
                print(json.dumps(dict(step=step,desc=desc,cost=cost,optimal=optimal,witness=bool(ir))),file=logs)
                if ir:
                    i=desc.pop('parent')
                    path=parents[i]['path']+[desc]
                    viable.append(dict(ir=ir,path=path,cost=cost))
                    if cost<best:
                        best=cost
                        (W/f'{args.label}_{cost}.ir').write_text(ir)
                        (W/f'{args.label}_{cost}.json').write_text(json.dumps(dict(seed=args.seed,path=path,cost=cost))+'\n')
                        print('best',cost,path,flush=True)
            logs.flush()
            viable.sort(key=lambda v:(v['cost'],repr(v['path'])))
            print('step',step,'jobs',len(jobs),'viable',Counter(v['cost'] for v in viable),flush=True)
            parents=viable[:args.beam]
            if not parents or best<667:
                break

if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--seed',default='best_early_outer.ir')
    p.add_argument('--label',default='cross')
    p.add_argument('--width',type=int,default=6)
    p.add_argument('--lengths',type=int,nargs='+',default=[1,2,3])
    p.add_argument('--steps',type=int,default=5)
    p.add_argument('--limit',type=int,default=650)
    p.add_argument('--beam',type=int,default=8)
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--random-seed',type=int,default=40)
    beam(p.parse_args())
