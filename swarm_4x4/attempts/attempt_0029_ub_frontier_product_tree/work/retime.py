"""Reallocate traces after shifting capture copies around a tested frontier."""
from collections import Counter, defaultdict
from itertools import combinations
from multiprocessing import Pool
from random import Random
import json
import sys

from frontier import Seed, W, ea, save
from window import spec


def try_moves(task):
    score,path,name,out=task
    seed=Seed((W/(name+'.ir')).read_text())
    trace=Seed(path.read_text())
    mobile,_=spec(path,seed,trace)
    readers=defaultdict(list)
    for op in trace.pg.ops:
        for s in op.srcs:
            readers[s].append(op.dest)
    movable={}
    for v,op in trace.ops.items():
        if op.code!='copy' or min(abs(v-k) for k in mobile)>18:
            continue
        first=max(32,op.srcs[0]+1,v-10)
        last=min(min(readers[v]),v+11)
        movable[v]=[10*(k-31)-1 for k in range(first,last+1) if k not in (v,v+1)]
    singles=[{v:q} for v,ts in movable.items() for q in ts]
    pairs=[]
    for u,v in combinations(movable,2):
        if trace.ops[v].srcs==(u,):
            continue
        pairs.extend({u:p,v:q} for p in movable[u] for q in movable[v] if p!=q)
    rng=Random(path.name)
    rng.shuffle(pairs)
    ct=Counter()
    verified=[]
    for edits in singles+pairs[:96]:
        pos=trace.pos|edits
        if any(pos[v]<=pos.get(s,0) for v in edits for s in trace.ops[v].srcs):
            continue
        if any(pos[v]>=pos[r] for v in edits for r in readers[v]):
            continue
        pg=ea.canonicalize_ssa(ea.SSAProgram(sorted(trace.pg.ops,key=lambda o:pos[o.dest]),trace.pg.outputs))
        a,s,exact=ea.solve_tier_exact(pg,cutoff=score,time_limit=.25)
        ct['optimal' if exact else 'filtered' if s<10**9 else 'unresolved']+=1
        if s<10**9:
            ct[f'cost_{s}']+=1
        if a is not None:
            f=save(pg,s,(path.stem,*sorted(edits.items())),out,a)
            verified.append((s,f,exact))
    return dict(seed=name,parent=path.name,counts=ct,verified=verified)


if __name__=='__main__':
    out=W/'retime'
    out.mkdir(exist_ok=True)
    found=[]
    for mode in ('full','swap'):
        for line in (W/(mode+'.jsonl')).read_text().splitlines():
            row=json.loads(line)
            for s,name,_ in row.get('verified',[]):
                found.append((s,W/mode/name,row['seed'],out))
    seen=set()
    counts=Counter()
    tasks=[]
    for t in sorted(found):
        s,path,name,_=t
        ids=path.stem.split('_')
        key=(path.parent.name,tuple(ids[:4]))
        if key in seen or counts[name]>=25:
            continue
        seen.add(key)
        counts[name]+=1
        tasks.append(t)
    Random(72).shuffle(tasks)
    with Pool(8) as pool:
        for row in pool.imap_unordered(try_moves,tasks):
            print(json.dumps(row),flush=True)
