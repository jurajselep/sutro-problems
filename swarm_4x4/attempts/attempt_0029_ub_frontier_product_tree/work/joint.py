"""Reassign both operand capture chains, alongside all other value tiers."""
import inspect
import json
from multiprocessing import Pool
from pathlib import Path
import sys
import time

from frontier import W, A
sys.path.insert(0, str(next(A.glob('attempt_0020*/work'))))
import search
import exact_alloc as ea


def fingerprint(ir):
    pg, _ = ea.parse_ir_to_ssa(ir)
    ids = {i:i for i in range(32)}
    order = []
    for op in pg.ops:
        src = tuple(ids[v] for v in op.srcs)
        if op.code == 'copy':
            ids[op.dest] = src[0]
            continue
        ids[op.dest] = 32 + len(order)
        order.append((op.code,tuple(sorted(src))))
    return tuple(order),tuple(ids[v] for v in pg.outputs)


def worker(task):
    name, target, seconds, out = task
    t = time.monotonic()
    with (out / (name.stem+'.jsonl')).open('w') as f:
        search.solve(name.read_text(),out/name.name,True,seconds,f,target)
    rows = [json.loads(s) for s in (out/(name.stem+'.jsonl')).read_text().splitlines()]
    last = dict(rows[-1])
    last.update(path=name.name,seed_score=rows[0]['seed_score'],plans=rows[0]['total_plans'],
                lb=next((r['full_relaxation_lower_bound'] for r in reversed(rows)
                         if 'full_relaxation_lower_bound' in r),None),
                time=round(time.monotonic()-t,2),target=target)
    return last


if __name__ == '__main__':
    workers, count = map(int, sys.argv[1:3])
    out = W / sys.argv[3]
    out.mkdir(exist_ok=True)
    controls = [(W/'incumbent.ir',666,12,out),(W/'outer.ir',670,12,out)]
    inputs = []
    for scan_path in map(Path,sys.argv[4:]):
        scan_dir = scan_path.with_suffix('')
        for line in scan_path.read_text().splitlines():
            try:
                row=json.loads(line)
            except json.JSONDecodeError:
                continue
            inputs.extend((score,scan_dir/path,row['seed']) for score,path,_ in row.get('verified',[]))
    seen = set()
    tasks = {s:[] for s in ('incumbent','outer')}
    for score,path,seed in sorted(inputs):
        key = (seed,fingerprint(path.read_text()))
        if key in seen:
            continue
        seen.add(key)
        if len(tasks[seed]) < count:
            tasks[seed].append((path,min(score-1,666 if seed=='incumbent' else 670),12,out))
    work = controls + [t for lst in tasks.values() for t in lst]
    with Pool(workers) as pool:
        for result in pool.imap_unordered(worker,work):
            print(json.dumps(result),flush=True)
