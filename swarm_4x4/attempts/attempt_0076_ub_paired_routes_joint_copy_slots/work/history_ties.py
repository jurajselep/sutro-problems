from base import *
import history as h
import json
import random
prior=set()
for path in [*A.glob('attempt_0069*/work/window*.json'),*A.glob('attempt_0069*/work/shortlist.json')]:
    prior.update(tuple(row[-1]) for row in json.loads(path.read_text()))
semantic=h.ea.decompile_semantics(h.seed)
look={semantic[o.dest]:i for i,o in enumerate(o for o in h.seed.ops if o.code!='copy')}
rng=random.Random(76)
ps=sorted(W.glob('*665.ir'))
rng.shuffle(ps)
attempts=[]
for path in ps:
    p,_=ea.parse_ir_to_ssa(path.read_text())
    sem=ea.decompile_semantics(p)
    q=tuple(look[sem[o.dest]] for o in p.ops if o.code!='copy')
    if q in prior:
        continue
    prior.add(q)
    attempts.append((path,q))
print('new exact-tie orders',len(attempts),flush=True)
for i,(path,q) in enumerate(attempts[:18]):
    print('exact-tie history',i,path.name,flush=True)
    h.search(q,76300+i,65)
    if list(W.glob('winner_76*.ir')):
        break
