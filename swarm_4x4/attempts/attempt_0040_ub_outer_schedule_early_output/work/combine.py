"""Select jointly retimed output trees from the measured one-output options."""
import argparse
import itertools
import json
import random
from collections import defaultdict
from early import ea,W,run
from tree_finish import variants

def jobs(seed,candidates,cutoff):
    pg=ea.parse_ir_to_ssa((W/seed).read_text())[0]
    yield from variants(pg,cutoff,0,40)
    pool=defaultdict(set)
    for path, limit in candidates:
        for row in map(json.loads,(W/path).read_text().splitlines()):
            if row['cost']>limit:
                continue
            c,params=next(iter(row['desc']['trees'].items()))
            if int(c) not in (0,10):
                pool[int(c)].add(tuple(params))
    pairs = []
    for c1,c2 in itertools.combinations(sorted(pool),2):
        for a,b in itertools.product(sorted(pool[c1]),sorted(pool[c2])):
            pairs.append({c1:a,c2:b})
    rng=random.Random(40)
    rng.shuffle(pairs)
    for choice in pairs:
        yield {'trees':choice},ea.rebuild_reduction_trees(pg,choice),cutoff

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--seed',default='combined_667_9-0-0.ir')
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--cutoff',type=int,default=667)
    a=p.parse_args()
    run(jobs(a.seed,[('trees.jsonl',670),('trees2.jsonl',669),('trees668.jsonl',668)],a.cutoff),'combine',a.workers)
