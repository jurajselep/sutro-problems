"""Combine an output-tail advance with an independent output's tree retiming."""
import argparse
import itertools
import json
from early import BASE, W, ea, run
from pull import pulls

def from_trace(base, log, limit):
    scores = [json.loads(line) for line in (W/log).read_text().splitlines()]
    scores.sort(key=lambda x:x['cost'])
    accepted = {json.dumps(s['desc'], sort_keys=True) for s in scores if s['cost']<=limit}
    for desc,new,_ in pulls(base,None,44,8,2):
        if json.dumps(desc,sort_keys=True) in accepted:
            yield desc,new

def variants(base, log, limit, cutoff, mode):
    seen = set()
    for pull,pg in from_trace(base,log,limit):
        key = tuple(o.dest for o in pg.ops)
        if key in seen:
            continue
        seen.add(key)
        if mode == 'tree':
            for c,t,d in itertools.product([0,4,8,12],range(15),[0,4]):
                opts = {c:(t,0,d,0)}
                yield dict(pull=pull,tree=opts), ea.rebuild_reduction_trees(pg,opts),cutoff
        else:
            for desc,new,_ in pulls(pg,None,16,5,1):
                if desc['output'] != pull['output']:
                    yield dict(first=pull,second=desc),new,cutoff

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--seed',default=None)
    p.add_argument('--log',default='pull.jsonl')
    p.add_argument('--limit',type=int,default=670)
    p.add_argument('--cutoff',type=int,default=670)
    p.add_argument('--workers',type=int,default=2)
    p.add_argument('--mode',choices=['tree','two'],default='two')
    p.add_argument('--label',default='paired')
    a = p.parse_args()
    base = BASE if not a.seed else ea.parse_ir_to_ssa((W/a.seed).read_text())[0]
    run(variants(base,a.log,a.limit,a.cutoff,a.mode),a.label,a.workers)
