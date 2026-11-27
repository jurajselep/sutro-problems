"""Add copy positions immediately around the two moved-operand live intervals."""
from collections import defaultdict
import json
from multiprocessing import Pool
from pathlib import Path
import sys

from frontier import Seed, W, ea
from joint import fingerprint
import targeted_allocator as search


def extra_slots(base, trial, movers, window):
    source_sets = {tuple(base.roots[s] for s in base.ops[m].srcs) for m in movers}
    ar = [op for op in trial.pg.ops if op.code != 'copy']
    captures = defaultdict(set)
    for index, op in enumerate(ar):
        if op.code != 'mul':
            continue
        sources = tuple(trial.roots[s] for s in op.srcs)
        if sources not in source_sets:
            continue
        for offset in window:
            k = index+offset
            if 0 <= k < len(ar):
                captures[k].update(sources)
    return {k:sorted(vs) for k,vs in captures.items()}


def worker(task):
    name, path, movers, target, out, window = task
    base = Seed((W/(name+'.ir')).read_text())
    ir = path.read_text()
    trial = Seed(ir)
    extras = extra_slots(base,trial,movers,window)
    search.EXTRA_CAPTURE = extras
    with (out/(path.stem+'.jsonl')).open('w') as log:
        search.solve(ir,out/path.name,True,15,log,target)
    rows = [json.loads(l) for l in (out/(path.stem+'.jsonl')).read_text().splitlines()]
    return dict(seed=name,path=path.name,input_score=rows[0]['seed_score'],
                plans=rows[0]['total_plans'],extra_slots=sum(map(len,extras.values())),
                lb=next((r['full_relaxation_lower_bound'] for r in reversed(rows)
                         if 'full_relaxation_lower_bound' in r),None),**rows[-1])


if __name__ == '__main__':
    count, workers = map(int,sys.argv[1:3])
    out=W/'targeted'
    out.mkdir(exist_ok=True)
    # Same-job controls expand slots around semantically identical products.
    tasks=[]
    counts=defaultdict(int)
    seen=set()
    found=[]
    for src in map(Path,sys.argv[3:]):
        for line in src.read_text().splitlines():
            row=json.loads(line)
            for s,f,_ in row.get('verified',[]):
                found.append((s,src.with_suffix('')/f,row['seed']))
    used=set()
    for score,path,name in sorted(found):
        key=(name,fingerprint(path.read_text()))
        if key in seen or counts[name]>=count:
            continue
        a=path.stem.split('_')
        if path.parent.name=='swap':
            movers=(int(a[1]),int(a[3]))
        else:
            movers=(int(a[2]),)
        counts[name]+=1
        seen.add(key)
        limit=min(score-1,666 if name=='incumbent' else 670)
        slots=(-5,-2,2,5)
        if name not in used:
            tasks.append((name,W/(name+'.ir'),movers,limit,out,slots))
            used.add(name)
        tasks.append((name,path,movers,limit,out,slots))
    with Pool(workers) as pool:
        for result in pool.imap_unordered(worker,tasks):
            print(json.dumps(result),flush=True)
