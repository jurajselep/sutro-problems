"""Reproduce the seeded schedule and exact replica-layout search."""
import concurrent.futures
import json
import multiprocessing as mp
import random
import sys
from collections import Counter
from pathlib import Path
from tempfile import TemporaryFile

from search import HERE, ROOT, ea, solve
N = int(sys.argv[1]) if len(sys.argv)>1 else 128
WORKERS = int(sys.argv[2]) if len(sys.argv)>2 else 4
EXTRA=Path(sys.argv[3]).resolve() if len(sys.argv)>3 else None
PREFIX=EXTRA.stem+'_' if EXTRA else ''

def shuffled(ir,k):
    rng=random.Random(200000+k)
    inputs, ops, outputs=ea.mm._parse(ir)
    # Preserve RAW, WAR and WAW dependencies for each physical address.
    users={}; last={}; preds=[]
    for i,(op,(d,*srcs)) in enumerate(ops):
        assert op=='copy' or len(srcs)==2
        deps={last[s] for s in srcs if s in last}
        if d in last: deps.add(last[d])
        deps.update(users.get(d,()))
        for s in srcs: users.setdefault(s,set()).add(i)
        users[d]=set()
        last[d]=i
        preds.append(deps)
    remaining=set(range(len(ops))); order=[]
    width=(1,3,6,12,32)[k%5]
    while remaining:
        ready=sorted(i for i in remaining if not preds[i]&remaining)
        if k%2:
            # Randomly advance a ready op from the oldest fixed-size window.
            admit=[i for i in ready if i<=ready[0]+width]
            pick=rng.choice(admit)
        else:
            pick=min(ready,key=lambda i:i+rng.uniform(0,width))
        remaining.remove(pick)
        order.append(ops[pick])
    return '\n'.join([','.join(map(str,inputs))]+[o+' '+','.join(map(str,vs)) for o,vs in order]+[','.join(map(str,outputs))])+'\n'

def run(pair):
    idx,path=pair
    file=PREFIX+(('base_'+str(idx)) if idx<4 else ('trial_'+str(idx).zfill(3)))
    seed=path.read_text() if idx<4 else shuffled(path.read_text(),idx)
    out=HERE/(file+'.ir')
    with TemporaryFile(mode='w+') as log:
        solve(seed,out,True,8,log)
        log.seek(0); rows=[json.loads(l) for l in log]
    last=rows[-1]
    bestlb=max((r['full_relaxation_lower_bound'] for r in rows if 'full_relaxation_lower_bound' in r),default=None)
    rec=dict(trial=idx,seed=str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path),seed_score=rows[0]['seed_score'],plans=rows[0]['total_plans'],
             dual_lower_bound=bestlb,elapsed=last['elapsed'],iterations=sum('iteration' in r for r in rows),
             result=last.get('result') or last.get('verified_score') or last.get('mip_status') or last.get('lp_status'))
    if out.exists():
        (HERE/(file+'_seed.ir')).write_text(seed)
    return rec

if __name__=='__main__':
    from itertools import cycle
    old=next((ROOT/'swarm_4x4/attempts').glob('attempt_0009*/work'))
    inputs=[ROOT/'swarm_4x4/BEST/best_4x4.ir',ROOT.parent/'sutro_rl/witnesses/xover_667.ir',
            old/'sa_pool/pool_cand_03_667.ir',old/'sa_pool/pool_cand_15_667.ir']
    sources=inputs + [p for p in sorted((old/'sa_pool').glob('*667.ir')) if p not in inputs]
    if EXTRA: sources=[EXTRA]
    with concurrent.futures.ProcessPoolExecutor(max_workers=WORKERS) as pool:
        with (HERE/(PREFIX+'batch.jsonl')).open('w') as f:
            jobs=[pool.submit(run,(i,sources[i%len(sources)])) for i in range(N)]
            for job in concurrent.futures.as_completed(jobs):
                r=job.result()
                print(json.dumps(r),file=f,flush=True)
                if isinstance(r['result'],int) and r['result']<667:
                    print('STRICT IMPROVEMENT',r,flush=True)
