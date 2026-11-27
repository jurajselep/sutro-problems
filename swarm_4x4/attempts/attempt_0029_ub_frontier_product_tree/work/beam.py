"""Chain two frontier moves whose output reductions are different."""
from collections import Counter
import json
from multiprocessing import Pool
from pathlib import Path
from random import Random
import sys

from frontier import Seed, W, ea, save
from joint import fingerprint
from window import identity


def worker(cfg):
    name, parent, sample, out = cfg
    seed = Seed((W/(name+'.ir')).read_text())
    trial = Seed(parent.read_text())
    stem=parent.stem.split('_')
    i,m=int(stem[1]),int(stem[2])
    moved=next(v for v,o in trial.ops.items()
               if o.code=='mul' and identity(trial,v)==identity(seed,m))
    jobs=[j for j in trial.jobs(6) if j[0]!=i]
    rng=Random(parent.name)
    rng.shuffle(jobs)
    nearby=[j for j in jobs if abs(j[1]-moved)<=17]
    chosen=nearby[:sample*2//3]
    chosen+= [j for j in jobs if j not in chosen][:sample-len(chosen)]
    scores=Counter()
    seen=set()
    results=[]
    for job in chosen:
        variants=list(trial.variants(*job))
        rng.shuffle(variants)
        for tree,rt,pg in variants[:7]:
            key=(tuple((o.code,o.srcs) for o in pg.ops),pg.outputs)
            if key in seen:
                scores['duplicate']+=1
                continue
            seen.add(key)
            a,s,opt=ea.solve_tier_exact(pg,cutoff=677,time_limit=.18)
            scores['optimal' if opt else 'filtered' if s<10**9 else 'unresolved']+=1
            if s<10**9:
                scores[f'cost_{s}']+=1
            if a is not None:
                scores['feasible']+=1
                if s<=673:
                    f=save(pg,s,(parent.stem,*job,tree,rt),out,a)
                    results.append((s,f,opt))
    return dict(seed=name,parent=parent.name,jobs=len(chosen),counts=scores,verified=results)


if __name__=='__main__':
    workers,parents,samples=map(int,sys.argv[1:])
    out=W/'beam'
    out.mkdir(exist_ok=True)
    raw=[]
    for line in (W/'full.jsonl').read_text().splitlines():
        row=json.loads(line)
        for s,f,_ in row.get('verified',[]):
            raw.append((s,W/'full'/f,row['seed']))
    tasks=[]
    used=set()
    ct=Counter()
    for score,path,name in sorted(raw):
        _,i,m,c,*_=path.stem.split('_')
        tag=(name,int(i),int(m),int(c))
        if tag in used or ct[name]>=parents:
            continue
        used.add(tag)
        ct[name]+=1
        tasks.append((name,path,samples,out))
    Random(59).shuffle(tasks)
    with Pool(workers) as pool:
        for row in pool.imap_unordered(worker,tasks):
            print(json.dumps(row),flush=True)
